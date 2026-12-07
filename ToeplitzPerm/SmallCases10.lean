import ToeplitzPerm.SmallCasesExt
import ToeplitzPerm.Ball10Data
import ToeplitzPerm.Ball10Part0
import ToeplitzPerm.Ball10Part1
import ToeplitzPerm.Ball10Part2
import ToeplitzPerm.Ball10Part3
import ToeplitzPerm.Ball10Part4
import ToeplitzPerm.Ball10Part5
import ToeplitzPerm.Ball10Part6
import ToeplitzPerm.Ball10Part7
import ToeplitzPerm.Ball10Part8
import ToeplitzPerm.Ball10Part9
import ToeplitzPerm.Ball10Part10
import ToeplitzPerm.Ball10Part11
import ToeplitzPerm.Ball10Part12
import ToeplitzPerm.Ball10Part13
import ToeplitzPerm.Ball10Part14
import ToeplitzPerm.Ball10Part15

/-!
# In-Kernel Verification of OEIS A374140 for `n = 10`

Same method as `SmallCases.lean` (analytic Δ-ball elimination via Theorem A(2) + Gurvits,
then exact in-kernel Ryser permanents for every permutation inside the ball), with an
`n`-specialized allocation-free Ryser evaluator. The ball is given as explicit literal blocks
(`Ball10Data.lean`) whose concatenation is proved equal to `permsInBall` by one kernel evaluation.
Zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only.
-/

open Finset BigOperators Matrix

namespace ToeplitzPerm

set_option maxRecDepth 200000 in
/-- Exact permanent of `T₀` for `n = 10`: `514651043730`. -/
theorem T0Nat_perm_10 : (T0Nat 10).permanent = 514651043730 := by
  have h := T0Nat_perm_eq_ryser' 9
  rw [ryserToeplitzFast_10_eq_col10Nat] at h
  have hr : ((ryserCol10Nat true (ryser10ColsFast (List.range 9)) true 0 0 0 0 0 0 0 0 0 0 : ℤ) -
      (ryserCol10Nat false (ryser10ColsFast (List.range 9)) true 0 0 0 0 0 0 0 0 0 0 : ℤ)) = 514651043730 := by
    decide +kernel
  exact Int.ofNat.inj (h.trans hr)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ball10_all : (permsInBall 9 49).all (ryser10LeCheck 514651043730) = true := by
  rw [permsInBall_eq_ball10Blocks, List.all_eq_true]
  intro l hl
  obtain ⟨blk, hblk, hl⟩ := List.mem_flatten.mp hl
  have key : ∀ b ∈ ball10Blocks, b.all (ryser10LeCheck 514651043730) = true := by
    intro b hb
    unfold ball10Blocks at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_0
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_1
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_2
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_3
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_4
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_5
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_6
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_7
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_8
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_9
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_10
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_11
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_12
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_13
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_14
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_15
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_16
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_17
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_18
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_19
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_20
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_21
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_22
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_23
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_24
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_25
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_26
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_27
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_28
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_29
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_30
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_31
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_32
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_33
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_34
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_35
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_36
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_37
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_38
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_39
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_40
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_41
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_42
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_43
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_44
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_45
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_46
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_47
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_48
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_49
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_50
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_51
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_52
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_53
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_54
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_55
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_56
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_57
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_58
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_59
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_60
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_61
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_62
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_63
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_64
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_65
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_66
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_67
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_68
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_69
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_70
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_71
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_72
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_73
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_74
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_75
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_76
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_77
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_78
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_79
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_80
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_81
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_82
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_83
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_84
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_85
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_86
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_87
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_88
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_89
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_90
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_91
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_92
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_93
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_94
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_95
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_96
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_97
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_98
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_99
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_100
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_101
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_102
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_103
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_104
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_105
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_106
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_107
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_108
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_109
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_110
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_111
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_112
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_113
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_114
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_115
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_116
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_117
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_118
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_119
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_120
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_121
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_122
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_123
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_124
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_125
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_126
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_127
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_128
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_129
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_130
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_131
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_132
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_133
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_134
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_135
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_136
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_137
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_138
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_139
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_140
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_141
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_142
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_143
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_144
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_145
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_146
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_147
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_148
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_149
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_150
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_151
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_152
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_153
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_154
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_155
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_156
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_157
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_158
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_159
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_160
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_161
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_162
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_163
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_164
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_165
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_166
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_167
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_168
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_169
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_170
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_171
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_172
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_173
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_174
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_175
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_176
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_177
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_178
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_179
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_180
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_181
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_182
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_183
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_184
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_185
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_186
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_187
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_188
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_189
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_190
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_191
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_192
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_193
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_194
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_195
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_196
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_197
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_198
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_199
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_200
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_201
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_202
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_203
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_204
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_205
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_206
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_207
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_208
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_209
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_210
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_211
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_212
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_213
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_214
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_215
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_216
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_217
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_218
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_219
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_220
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_221
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_222
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_223
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_224
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_225
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_226
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_227
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_228
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_229
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_230
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_231
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_232
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_233
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_234
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_235
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_236
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_237
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_238
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_239
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_240
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_241
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_242
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_243
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_244
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_245
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_246
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_247
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_248
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_249
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_250
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_251
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_252
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_253
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_254
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_255
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_256
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_257
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_258
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_259
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_260
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_261
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_262
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_263
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_264
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_265
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_266
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_267
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_268
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_269
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_270
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_271
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_272
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_273
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_274
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_275
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_276
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_277
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_278
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_279
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_280
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_281
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_282
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_283
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_284
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_285
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_286
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_287
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_288
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_289
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_290
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_291
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_292
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_293
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_294
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_295
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_296
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_297
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_298
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_299
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_300
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_301
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_302
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_303
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_304
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_305
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_306
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_307
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_308
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_309
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_310
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_311
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_312
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_313
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_314
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_315
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_316
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_317
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_318
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_319
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_320
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_321
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_322
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_323
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_324
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_325
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_326
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_327
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_328
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_329
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_330
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_331
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_332
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_333
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_334
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_335
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_336
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_337
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_338
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_339
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_340
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_341
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_342
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_343
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_344
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_345
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_346
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_347
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_348
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_349
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_350
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_351
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_352
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_353
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_354
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_355
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_356
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_357
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_358
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_359
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_360
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_361
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_362
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_363
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_364
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_365
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_366
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_367
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_368
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_369
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_370
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_371
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_372
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_373
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_374
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_375
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_376
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_377
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_378
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_379
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_380
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_381
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_382
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_383
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_384
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_385
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_386
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_387
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_388
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_389
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_390
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_391
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_392
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_393
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_394
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_395
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_396
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_397
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_398
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_399
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_400
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_401
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_402
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_403
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_404
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_405
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_406
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_407
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_408
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_409
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_410
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_411
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_412
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_413
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_414
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_415
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_416
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_417
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_418
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_419
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_420
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_421
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_422
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_423
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_424
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_425
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_426
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_427
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_428
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_429
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_430
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_431
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_432
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_433
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_434
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_435
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_436
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_437
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_438
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_439
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_440
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_441
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_442
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_443
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_444
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_445
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_446
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_447
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_448
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_449
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_450
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_451
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_452
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_453
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_454
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_455
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_456
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_457
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_458
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_459
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_460
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_461
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_462
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_463
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_464
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_465
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_466
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_467
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_468
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_469
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_470
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_471
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_472
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_473
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_474
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_475
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_476
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_477
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_478
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_479
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_480
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_481
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_482
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_483
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_484
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_485
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_486
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_487
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_488
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_489
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_490
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_491
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_492
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_493
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_494
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_495
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_496
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_497
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_498
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_499
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_500
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_501
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_502
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_503
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_504
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_505
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_506
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_507
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_508
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_509
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_510
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_511
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_512
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_513
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_514
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_515
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_516
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_517
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_518
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_519
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_520
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_521
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_522
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_523
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_524
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_525
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_526
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_527
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_528
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_529
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_530
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_531
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_532
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_533
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_534
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_535
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_536
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_537
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_538
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_539
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_540
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_541
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_542
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_543
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_544
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_545
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_546
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_547
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_548
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_549
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_550
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_551
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_552
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_553
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_554
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_555
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_556
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_557
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_558
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_559
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_560
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_561
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_562
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_563
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_564
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_565
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_566
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_567
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_568
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_569
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_570
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_571
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_572
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_573
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_574
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_575
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_576
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_577
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_578
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_579
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_580
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_581
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_582
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_583
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_584
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ball10_blk_585
    simp at hb
  exact List.all_eq_true.mp (key blk hblk) l hl

set_option maxHeartbeats 4000000 in
/-- **In-kernel proof of `OEIS_A374140_At 10`** (zero `native_decide`, zero `sorry`). -/
theorem oeis_a374140_at_10 : OEIS_A374140_At 10 := by
  let dq : Fin 10 → ℝ := ![120655/1000000, 148322/1000000, 181864/1000000, 216456/1000000, 240198/1000000, 240198/1000000, 216456/1000000, 181864/1000000, 148322/1000000, 120655/1000000]
  refine oeis_at_of_ballCheck_gen (m := 9) (by omega) 49 dq ?_ ?_ ?_ ?_ ?_ (ryser10LeCheck 514651043730)
    (fun l hl => by rw [T0Nat_perm_10]; exact ryser10LeCheck_sound 514651043730 l hl) ball10_all
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · intro i; fin_cases i <;> norm_num [dq]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dq, T0_apply, natDist,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  · rw [show (T0Nat (9 + 1)).permanent = 514651043730 from T0Nat_perm_10]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
      dq, T0_apply, natDist, Nat.factorial,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

end ToeplitzPerm
