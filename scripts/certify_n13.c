#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;

static void print_i128(i128 x) {
    if (x == 0) { putchar('0'); return; }
    if (x < 0) { putchar('-'); x = -x; }
    char buf[64];
    int p = 0;
    while (x > 0) { buf[p++] = '0' + (int)(x % 10); x /= 10; }
    while (p--) putchar(buf[p]);
}

static i128 perm_ryser_exact(int n, const int A[16][16]) {
    int64_t row_sum[16];
    for (int i = 0; i < n; i++) row_sum[i] = 0;
    i128 total = 0;
    uint32_t max_mask = 1u << n;
    uint32_t prev = 0;
    for (uint32_t k = 1; k < max_mask; k++) {
        uint32_t g = k ^ (k >> 1);
        uint32_t diff = g ^ prev;
        int col = __builtin_ctz(diff);
        if (g & diff) {
            for (int i = 0; i < n; i++) row_sum[i] += A[i][col];
        } else {
            for (int i = 0; i < n; i++) row_sum[i] -= A[i][col];
        }
        i128 prod = 1;
        for (int i = 0; i < n; i++) prod *= (i128)row_sum[i];
        if ((n - __builtin_popcount(g)) & 1) total -= prod;
        else total += prod;
        prev = g;
    }
    return total;
}

static void sinkhorn_vec(int n, const double A[16][16], double d[16], int max_it) {
    double nd[16];
    for (int it = 0; it < max_it; it++) {
        double maxerr = 0.0;
        for (int i = 0; i < n; i++) {
            double s = 0.0;
            for (int j = 0; j < n; j++) s += A[i][j] * d[j];
            nd[i] = sqrt(d[i] / s);
            double err = fabs(d[i] * s - 1.0);
            if (err > maxerr) maxerr = err;
        }
        for (int i = 0; i < n; i++) d[i] = nd[i];
        if (maxerr < 1e-11) break;
    }
}

static double certified_logcap_lb_warm(int n, const double A[16][16], const double d_init[16]) {
    double d[16];
    for (int i = 0; i < n; i++) d[i] = d_init[i];
    sinkhorn_vec(n, A, d, 80);
    double P[16][16], rs[16], smax = 0.0;
    for (int i = 0; i < n; i++) {
        rs[i] = 0.0;
        for (int j = 0; j < n; j++) {
            P[i][j] = d[i] * A[i][j] * d[j];
            rs[i] += P[i][j];
        }
        if (rs[i] > smax) smax = rs[i];
    }
    double scale = 1.0 / (smax * (1.0 + 1e-12));
    double e[16], E = 0.0;
    for (int i = 0; i < n; i++) {
        e[i] = 1.0 - rs[i] * scale;
        if (e[i] < 0.0) return -1e100;
        E += e[i];
    }
    double lb = 0.0;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            double q = P[i][j] * scale + (E > 0.0 ? (e[i] * e[j] / E) : 0.0);
            lb += q * log(A[i][j] / q);
        }
    }
    return lb - 1e-7;
}

static int G_n, G_m, G_max2delta;
static int G_pi[16], G_used[16];
static double G_d0[16], G_W0[16], G_base_dual;
static long long G_cnt_delta, G_cnt_fast, G_cnt_ryser, G_cnt_viol;
static double G_log_perm_id, G_log_fact_div;
static i128 G_perm_id;
static int G_min_nonid_pi[16];
static i128 G_min_nonid_perm;
static double G_log_tab[16];

static void dfs(int pos, int cur2delta, double fast_dual_add) {
    if (pos == G_m) {
        if (cur2delta == 0) return;
        G_cnt_delta++;
        // Fast O(1) certified dual bound using exact doubly stochastic Q0
        if (G_log_fact_div + (G_base_dual + fast_dual_add - 1e-7) > G_log_perm_id + 1e-6) {
            G_cnt_fast++;
            return;
        }
        double Ad[16][16];
        for (int i = 0; i < G_n; i++)
            for (int j = 0; j < G_n; j++)
                Ad[i][j] = (i == j) ? 1.0 : (double)G_pi[abs(i - j) - 1];
        double lb_logcap = certified_logcap_lb_warm(G_n, Ad, G_d0);
        if (G_log_fact_div + lb_logcap > G_log_perm_id + 1e-6) {
            return;
        }
        G_cnt_ryser++;
        int Ai[16][16];
        for (int i = 0; i < G_n; i++)
            for (int j = 0; j < G_n; j++)
                Ai[i][j] = (i == j) ? 1 : G_pi[abs(i - j) - 1];
        i128 val = perm_ryser_exact(G_n, Ai);
        if (val <= G_perm_id) G_cnt_viol++;
        if (G_min_nonid_perm == 0 || val < G_min_nonid_perm) {
            G_min_nonid_perm = val;
            memcpy(G_min_nonid_pi, G_pi, sizeof(G_pi));
        }
        return;
    }
    int d = pos + 1;
    for (int v = 1; v <= G_m; v++) {
        if (G_used[v]) continue;
        int add = (v - d) * (v - d);
        if (cur2delta + add > G_max2delta) continue;
        G_used[v] = 1;
        G_pi[pos] = v;
        dfs(pos + 1, cur2delta + add, fast_dual_add + G_W0[d] * (G_log_tab[v] - G_log_tab[d]));
        G_used[v] = 0;
    }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    for (int v = 1; v < 16; v++) G_log_tab[v] = log((double)v);

    for (int n = 13; n <= 13; n++) {
        G_n = n;
        G_m = n - 1;
        int Ai[16][16];
        double Ad[16][16];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                Ai[i][j] = (i == j) ? 1 : abs(i - j);
                Ad[i][j] = (double)Ai[i][j];
            }
        G_perm_id = perm_ryser_exact(n, Ai);
        G_log_perm_id = log((double)G_perm_id);
        G_log_fact_div = 0.0;
        for (int k = 1; k <= n; k++) G_log_fact_div += log((double)k / (double)n);

        for (int i = 0; i < n; i++) G_d0[i] = 1.0;
        sinkhorn_vec(n, Ad, G_d0, 500);
        // Build exact doubly stochastic Q0 for fast dual filter
        double P0[16][16], rs[16], smax = 0.0;
        for (int i = 0; i < n; i++) {
            rs[i] = 0.0;
            for (int j = 0; j < n; j++) {
                P0[i][j] = G_d0[i] * Ad[i][j] * G_d0[j];
                rs[i] += P0[i][j];
            }
            if (rs[i] > smax) smax = rs[i];
        }
        double scale = 1.0 / (smax * (1.0 + 1e-12));
        double e[16], E = 0.0;
        for (int i = 0; i < n; i++) { e[i] = 1.0 - rs[i] * scale; E += e[i]; }
        G_base_dual = 0.0;
        memset(G_W0, 0, sizeof(G_W0));
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                double q = P0[i][j] * scale + (E > 0.0 ? (e[i] * e[j] / E) : 0.0);
                G_base_dual += q * log(Ad[i][j] / q);
                if (i != j) G_W0[abs(i - j)] += q;
            }
        }
        // Compute exact upper bound on log(cap(id)) by evaluating objective at G_d0
        double lc_id_ub = 0.0;
        for (int i = 0; i < n; i++) {
            double s = 0.0;
            for (int j = 0; j < n; j++) s += Ad[i][j] * G_d0[j];
            lc_id_ub += log(s) - log(G_d0[i]);
        }
        // Conservative lower bound on log(cap(id)) is G_base_dual - 1e-7
        double log_rho_ub = G_log_perm_id - (G_log_fact_div + G_base_dual - 1e-7);
        G_max2delta = (int)ceil(4.5 * (n - 1) * (n - 1) * (log_rho_ub + 1e-4));

        G_cnt_delta = G_cnt_fast = G_cnt_ryser = G_cnt_viol = 0;
        G_min_nonid_perm = 0;
        memset(G_used, 0, sizeof(G_used));
        dfs(0, 0, 0.0);

        printf("n=%2d (12!=479,001,600): perm(id)=", n); print_i128(G_perm_id);
        printf("\n  max(2*Delta)=%d | checked_in_ball=%lld | killed_by_Q0_fast=%lld | ryser_survivors=%lld | VIOLATIONS=%lld\n",
               G_max2delta, G_cnt_delta, G_cnt_fast, G_cnt_ryser, G_cnt_viol);
        printf("  runner-up pi=(");
        for (int i = 0; i < G_m; i++) printf("%d%s", G_min_nonid_pi[i], i + 1 < G_m ? "," : "");
        printf(") perm="); print_i128(G_min_nonid_perm);
        printf(" (+%.3f%%)\n", 100.0 * ((double)G_min_nonid_perm - (double)G_perm_id) / (double)G_perm_id);
    }
    return 0;
}
