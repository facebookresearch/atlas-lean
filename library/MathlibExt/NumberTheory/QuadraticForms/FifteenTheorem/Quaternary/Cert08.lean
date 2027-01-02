/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 160 to 179

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 160 to 179, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 160. -/
def basis160 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, -1], [0, 0, -1, -4], [0, 0, -1, 2]]

/-- Representations of small integers by escalator 160, part 0. -/
def wit160_0 : List (ℕ × List ℤ) :=
  [(5, [0, -1, 0, -1]), (13, [-2, -2, 0, -1]), (21, [-4, -1, 0, -1]), (29, [-4, -2, -2, -1]),
    (37, [-5, -2, -2, 0]), (53, [-6, -3, -2, -1]), (61, [-7, -2, -2, 0])]

/-- Representations of small integers by escalator 160. -/
def wit160 : List (ℕ × List ℤ) :=
  wit160_0

/-- Escalator 160 represents every positive integer. -/
theorem reps_160 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_160) m :=
  reps_of_certOK (B := basis160) (e := 4) (d := 66) (K := 1) (S := 2) (b := 11)
    (n₀ := 66) (t := 0) (W := wit160) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_160 (hT : TernaryFacts) : ClassOK 160 :=
  fun m hm _ => reps_160 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 161. -/
def basis161 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, -2], [0, -1, 1, -1], [0, 0, 0, -3]]

/-- Representations of small integers by escalator 161, part 0. -/
def wit161_0 : List (ℕ × List ℤ) :=
  [(5, [0, -1, -1, -1]), (13, [-2, -2, -2, -1]), (21, [-4, -1, -1, -1]), (29, [-4, -3, -2, -1]),
    (37, [-4, -4, -2, -1])]

/-- Representations of small integers by escalator 161. -/
def wit161 : List (ℕ × List ℤ) :=
  wit161_0

/-- Escalator 161 represents every positive integer. -/
theorem reps_161 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_161) m :=
  reps_of_certOK (B := basis161) (e := 4) (d := 39) (K := 1) (S := 2) (b := 10)
    (n₀ := 39) (t := 0) (W := wit161) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_161 (hT : TernaryFacts) : ClassOK 161 :=
  fun m hm _ => reps_161 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 162. -/
def basis162 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 4], [0, 0, 0, 9]]

/-- Representations of small integers by escalator 162, part 0. -/
def wit162_0 : List (ℕ × List ℤ) :=
  [(7, [-1, -1, -1, -1]), (15, [-3, -1, -1, -1]), (23, [-4, -1, 0, -1]), (31, [-5, -1, -1, -1]),
    (39, [-5, -1, -1, 1]), (47, [-5, -1, -2, -2]), (55, [-7, -1, -1, -1]), (71, [-8, -1, 0, -1]),
    (79, [-8, -1, -2, -1]), (87, [-9, -1, -1, -1]), (95, [-9, -1, -1, 1]), (103, [-9, -1, -2, -2]),
    (111, [-9, -4, -1, -1]), (119, [-9, -4, -1, 1]), (127, [-11, -1, -1, -1]),
    (143, [-11, -1, -2, -2]), (151, [-12, -1, 0, -1]), (159, [-12, -1, -2, -1]),
    (167, [-12, -3, -2, -1]), (183, [-13, -1, -1, 1]), (191, [-13, -1, -2, -2]),
    (199, [-13, -4, -1, -1]), (215, [-13, -5, -1, -1]), (223, [-13, -5, -2, -2]),
    (231, [-15, -1, -1, -1]), (239, [-15, -1, -1, 1]), (247, [-15, -1, -2, -2]),
    (255, [-15, -4, -1, -1]), (263, [-16, -1, 0, -1]), (271, [-16, -1, -2, -1]),
    (287, [-16, -1, -2, 1]), (295, [-17, -1, -1, -1])]

/-- Representations of small integers by escalator 162, part 1. -/
def wit162_1 : List (ℕ × List ℤ) :=
  [(303, [-17, -1, -1, 1]), (311, [-17, -1, -2, -2]), (319, [-17, -4, -1, -1]),
    (327, [-17, -4, -1, 1])]

/-- Representations of small integers by escalator 162. -/
def wit162 : List (ℕ × List ℤ) :=
  wit162_0 ++ wit162_1

/-- Escalator 162 represents every positive integer. -/
theorem reps_162 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_162) m :=
  reps_of_certOK (B := basis162) (e := 4) (d := 333) (K := 1) (S := 2) (b := 13)
    (n₀ := 333) (t := 0) (W := wit162) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_162 (hT : TernaryFacts) : ClassOK 162 :=
  fun m hm _ => reps_162 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 163. -/
def basis163 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 163, part 0. -/
def wit163_0 : List (ℕ × List ℤ) :=
  [(7, [-1, -1, 0, -1]), (15, [-3, -1, 0, -1]), (23, [-4, -1, -1, -1]), (31, [-5, -1, 0, -1]),
    (39, [-3, -4, -2, -1])]

/-- Representations of small integers by escalator 163. -/
def wit163 : List (ℕ × List ℤ) :=
  wit163_0

/-- Escalator 163 represents every positive integer. -/
theorem reps_163 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_163) m :=
  reps_of_certOK (B := basis163) (e := 4) (d := 45) (K := 1) (S := 2) (b := 10)
    (n₀ := 45) (t := 0) (W := wit163) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_163 (hT : TernaryFacts) : ClassOK 163 :=
  fun m hm _ => reps_163 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 164. -/
def basis164 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 1], [0, 0, 0, 9]]

/-- Representations of small integers by escalator 164, part 0. -/
def wit164_0 : List (ℕ × List ℤ) :=
  [(7, [-1, -1, 0, -1]), (15, [-3, -1, 0, -1]), (23, [-2, -2, -1, 1]), (31, [-5, -1, 0, -1]),
    (39, [-3, -4, 0, -1]), (47, [-6, -2, -1, -1]), (55, [-7, -1, 0, -1]), (71, [-7, -2, -2, -1]),
    (79, [-7, -4, 0, -1]), (87, [-9, -1, 0, -1]), (95, [-7, -5, -2, -1]), (103, [-9, -2, -2, -1]),
    (111, [-10, -2, -1, -1]), (119, [-10, -2, -1, 1]), (127, [-11, -1, 0, -1]),
    (143, [-11, -2, -2, -1]), (151, [-11, -4, 0, -1]), (159, [-11, -3, -2, -2]),
    (167, [-11, -5, -2, -1]), (183, [-11, -6, -2, -1]), (191, [-13, -2, -2, -1]),
    (199, [-13, -4, 0, -1]), (215, [-14, -2, -1, 1]), (223, [-14, -4, -1, -1]),
    (231, [-15, -1, 0, -1]), (239, [-14, -4, -1, 1]), (247, [-15, -2, -2, -1]),
    (255, [-15, -4, 0, -1]), (263, [-15, -3, -2, -2]), (271, [-15, -5, -2, -1]),
    (287, [-15, -6, -2, -1]), (295, [-17, -1, 0, -1])]

/-- Representations of small integers by escalator 164, part 1. -/
def wit164_1 : List (ℕ × List ℤ) :=
  [(303, [-15, -4, -4, -1]), (311, [-17, -2, -2, -1]), (319, [-17, -4, 0, -1]),
    (327, [-17, -3, -2, -2]), (335, [-18, -2, -1, -1]), (343, [-18, -2, -1, 1]),
    (359, [-15, -9, -2, -2]), (367, [-19, -1, 0, -1]), (383, [-19, -2, -2, -1]),
    (391, [-19, -4, 0, -1]), (399, [-19, -3, -2, -2]), (407, [-19, -5, -2, -1]),
    (415, [-19, -5, -2, -2]), (431, [-18, -8, -1, -1]), (439, [-19, -4, -4, -1])]

/-- Representations of small integers by escalator 164. -/
def wit164 : List (ℕ × List ℤ) :=
  wit164_0 ++ wit164_1

/-- Escalator 164 represents every positive integer. -/
theorem reps_164 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_164) m :=
  reps_of_certOK (B := basis164) (e := 4) (d := 441) (K := 1) (S := 2) (b := 13)
    (n₀ := 441) (t := 0) (W := wit164) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_164 (hT : TernaryFacts) : ClassOK 164 :=
  fun m hm _ => reps_164 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 165. -/
def basis165 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 0], [0, 0, -1, -1], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 165, part 0. -/
def wit165_0 : List (ℕ × List ℤ) :=
  [(5, [0, -1, -1, 0])]

/-- Representations of small integers by escalator 165. -/
def wit165 : List (ℕ × List ℤ) :=
  wit165_0

/-- Escalator 165 represents every positive integer. -/
theorem reps_165 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_165) m :=
  reps_of_certOK (B := basis165) (e := 4) (d := 12) (K := 1) (S := 2) (b := 8)
    (n₀ := 12) (t := 0) (W := wit165) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_165 (hT : TernaryFacts) : ClassOK 165 :=
  fun m hm _ => reps_165 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 166. -/
def basis166 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -3], [0, 0, 0, -6], [0, 0, -1, -2]]

/-- Representations of small integers by escalator 166, part 0. -/
def wit166_0 : List (ℕ × List ℤ) :=
  [(5, [0, -1, -1, 0]), (13, [-2, -2, -1, 0]), (21, [-4, -1, -1, 0]), (29, [-3, -2, -2, 0]),
    (37, [-4, -1, -1, -2]), (53, [-6, -3, -1, 0]), (61, [-6, -2, -1, -2]), (69, [-8, -1, -1, 0]),
    (77, [-7, -2, -2, -2]), (85, [-8, -1, -1, -2]), (93, [-8, -4, -1, 0]), (101, [-9, -2, -2, 0]),
    (109, [-10, -2, -1, 0]), (133, [-10, -3, -1, -2])]

/-- Representations of small integers by escalator 166. -/
def wit166 : List (ℕ × List ℤ) :=
  wit166_0

/-- Escalator 166 represents every positive integer. -/
theorem reps_166 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_166) m :=
  reps_of_certOK (B := basis166) (e := 4) (d := 138) (K := 1) (S := 2) (b := 12)
    (n₀ := 138) (t := 0) (W := wit166) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_166 (hT : TernaryFacts) : ClassOK 166 :=
  fun m hm _ => reps_166 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 167. -/
def basis167 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -3], [0, 0, 0, -6], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 167, part 0. -/
def wit167_0 : List (ℕ × List ℤ) :=
  [(5, [0, -1, -1, 0]), (13, [-2, -2, -1, 0]), (21, [-4, -1, -1, 0]), (29, [-4, -2, -1, -1]),
    (37, [-4, -3, -1, -1]), (53, [-6, -3, -1, 0]), (61, [-6, -3, -1, 1]), (69, [-8, -1, -1, 0]),
    (77, [-8, -2, -1, -1]), (85, [-8, -3, -1, -1]), (93, [-8, -4, -1, 0]), (101, [-9, -2, -2, 0]),
    (109, [-10, -2, -1, 0]), (133, [-10, -4, -1, -1]), (141, [-11, -2, -2, 0]),
    (149, [-12, -1, -1, 0])]

/-- Representations of small integers by escalator 167. -/
def wit167 : List (ℕ × List ℤ) :=
  wit167_0

/-- Escalator 167 represents every positive integer. -/
theorem reps_167 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_167) m :=
  reps_of_certOK (B := basis167) (e := 4) (d := 156) (K := 1) (S := 2) (b := 12)
    (n₀ := 156) (t := 0) (W := wit167) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_167 (hT : TernaryFacts) : ClassOK 167 :=
  fun m hm _ => reps_167 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 168. -/
def basis168 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 168. -/
def wit168 : List (ℕ × List ℤ) :=
  []

/-- Escalator 168 represents every positive integer. -/
theorem reps_168 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_168) m :=
  reps_of_certOK (B := basis168) (e := 4) (d := 6) (K := 1) (S := 2) (b := 7)
    (n₀ := 6) (t := 0) (W := wit168) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_168 (hT : TernaryFacts) : ClassOK 168 :=
  fun m hm _ => reps_168 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 169. -/
def basis169 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -5], [0, 0, 0, -10], [0, 0, -1, -2]]

/-- Representations of small integers by escalator 169, part 0. -/
def wit169_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -2, -1, 0]), (35, [-4, -1, -2, -1]), (60, [-6, -3, -1, 1]), (65, [-7, -2, -1, 1]),
    (85, [-8, -2, -2, -1]), (110, [-9, -4, -1, 0]), (115, [-8, -5, -2, -1]),
    (135, [-10, -3, -2, 1]), (165, [-12, -2, -2, -1]), (185, [-13, -2, -1, 1]),
    (190, [-13, -2, -2, -1]), (210, [-13, -3, -1, 2]), (215, [-14, -1, -2, -1]),
    (235, [-12, -7, -2, -1]), (265, [-16, -2, -1, 0]), (285, [-16, -4, -1, 0]),
    (290, [-15, -6, -1, 0]), (310, [-17, -2, -2, -1]), (335, [-17, -1, -2, 2]),
    (365, [-18, -3, -1, 2]), (375, [-18, -5, -2, -1]), (385, [-19, -3, -1, 1]),
    (390, [-19, -4, -1, 0]), (410, [-19, -2, -3, -2]), (415, [-19, -3, -2, 2]),
    (465, [-21, -3, -1, 1]), (490, [-21, -2, -3, -2]), (515, [-21, -3, -4, 0]),
    (565, [-23, -4, -2, 0]), (590, [-23, -5, -1, -2]), (615, [-22, -3, -2, -5]),
    (665, [-25, -2, -3, -1])]

/-- Representations of small integers by escalator 169, part 1. -/
def wit169_1 : List (ℕ × List ℤ) :=
  [(690, [-25, -6, -1, 0]), (715, [-25, -7, -2, 0]), (790, [-27, -5, -1, -2]),
    (815, [-25, -7, -6, -2]), (865, [-29, -3, -1, 1]), (890, [-29, -2, -3, -2]),
    (915, [-29, -3, -4, 0]), (965, [-30, -6, -1, 0]), (1015, [-31, -3, -2, 2]),
    (1065, [-32, -3, -1, 2]), (1090, [-30, -7, -6, -2]), (1115, [-33, -3, -2, 0]),
    (1165, [-34, -2, -1, 0]), (1190, [-33, -7, -3, 0]), (1265, [-35, -2, -3, -1]),
    (1290, [-35, -6, -1, 0]), (1315, [-36, -1, -2, -1]), (1365, [-36, -6, -2, -1]),
    (1390, [-37, -2, -2, -1]), (1415, [-37, -1, -2, 2]), (1465, [-38, -2, -2, -1]),
    (1490, [-38, -1, -2, 2]), (1515, [-38, -3, -4, -1]), (1565, [-39, -3, -3, -1]),
    (1590, [-39, -6, -2, -1]), (1615, [-39, -5, -4, -2]), (1690, [-41, -2, -1, 0]),
    (1715, [-39, -7, -6, 0])]

/-- Representations of small integers by escalator 169. -/
def wit169 : List (ℕ × List ℤ) :=
  wit169_0 ++ wit169_1

/-- Escalator 169 represents every positive integer except 15. -/
theorem reps_169 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) (ht : m ≠ 15) :
    Represents (ofList 4 escalator4_169) m :=
  reps_of_certOK (B := basis169) (e := 2) (d := 430) (K := 2) (S := 3) (b := 7)
    (n₀ := 1720) (t := 15) (W := wit169) hT.reps_125 (by decide +kernel) m hm
    ht

theorem classOK_169 (hT : TernaryFacts) : ClassOK 169 :=
  fun m hm h => reps_169 hT m hm (h (169, 15) (by decide) rfl)

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 170. -/
def basis170 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 170. -/
def wit170 : List (ℕ × List ℤ) :=
  []

/-- Escalator 170 represents every positive integer. -/
theorem reps_170 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_170) m :=
  reps_of_certOK (B := basis170) (e := 4) (d := 5) (K := 1) (S := 2) (b := 7)
    (n₀ := 5) (t := 0) (W := wit170) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_170 (hT : TernaryFacts) : ClassOK 170 :=
  fun m hm _ => reps_170 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 171. -/
def basis171 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 171, part 0. -/
def wit171_0 : List (ℕ × List ℤ) :=
  [(7, [0, -1, 0, -1]), (15, [-2, -2, 0, -1]), (23, [-4, -1, 0, -1]), (31, [-3, -2, -1, 1]),
    (39, [-5, 0, -1, 1]), (47, [-6, -2, 0, -1])]

/-- Representations of small integers by escalator 171. -/
def wit171 : List (ℕ × List ℤ) :=
  wit171_0

/-- Escalator 171 represents every positive integer. -/
theorem reps_171 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_171) m :=
  reps_of_certOK (B := basis171) (e := 4) (d := 54) (K := 1) (S := 2) (b := 10)
    (n₀ := 54) (t := 0) (W := wit171) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_171 (hT : TernaryFacts) : ClassOK 171 :=
  fun m hm _ => reps_171 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 172. -/
def basis172 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 1], [0, 0, 0, 9]]

/-- Representations of small integers by escalator 172, part 0. -/
def wit172_0 : List (ℕ × List ℤ) :=
  [(7, [0, -1, 0, -1]), (15, [-2, -2, 0, -1]), (23, [-4, -1, 0, -1]), (31, [-2, -3, -2, -1]),
    (39, [-5, -1, -1, 1]), (47, [-6, -2, 0, -1]), (55, [-6, -3, 0, -1]), (71, [-8, -1, 0, -1]),
    (79, [-7, -3, -1, 1]), (87, [-8, -2, -2, -1]), (95, [-9, -1, -1, 1]), (103, [-8, -3, -2, 1]),
    (111, [-10, -2, 0, -1]), (119, [-10, -3, 0, -1]), (127, [-10, -3, -2, -1]),
    (143, [-9, -5, -3, -1]), (151, [-12, -1, 0, -1]), (159, [-10, -2, 0, -3]),
    (167, [-12, -2, -2, -1]), (183, [-13, -1, -1, 1]), (191, [-12, -5, -2, -1]),
    (199, [-13, -3, -1, 1]), (215, [-14, -3, 0, -1]), (223, [-14, -3, -2, -1]),
    (231, [-14, -4, -2, -1]), (239, [-15, -1, -1, 1]), (247, [-14, -4, -2, 1]),
    (255, [-15, -3, -1, 1]), (263, [-16, -1, 0, -1]), (271, [-15, -3, -3, -1]),
    (287, [-16, -4, 0, -1]), (295, [-16, -3, -2, 1])]

/-- Representations of small integers by escalator 172, part 1. -/
def wit172_1 : List (ℕ × List ℤ) :=
  [(303, [-17, -1, -1, 1]), (311, [-14, -7, -4, -1]), (319, [-17, -3, -1, 1]),
    (327, [-16, -4, 0, -3]), (335, [-18, -2, 0, -1]), (343, [-18, -3, 0, -1]),
    (359, [-18, -4, -2, -1]), (367, [-17, -5, -1, -3]), (383, [-18, -2, 0, -3]),
    (391, [-19, -3, -1, 1]), (399, [-18, -4, -2, -3]), (407, [-20, -1, 0, -1]),
    (415, [-18, -7, 0, -1]), (431, [-20, -4, 0, -1]), (439, [-20, -3, -2, 1]),
    (447, [-20, -5, -2, -1]), (455, [-21, -1, -1, 1]), (463, [-20, -6, -2, -1]),
    (471, [-21, -3, -1, 1]), (479, [-20, -4, -4, -1]), (487, [-21, -3, -3, -1]),
    (503, [-22, -3, 0, -1]), (511, [-22, -3, -2, -1]), (519, [-22, -4, -2, -1])]

/-- Representations of small integers by escalator 172. -/
def wit172 : List (ℕ × List ℤ) :=
  wit172_0 ++ wit172_1

/-- Escalator 172 represents every positive integer. -/
theorem reps_172 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_172) m :=
  reps_of_certOK (B := basis172) (e := 4) (d := 522) (K := 1) (S := 2) (b := 14)
    (n₀ := 522) (t := 0) (W := wit172) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_172 (hT : TernaryFacts) : ClassOK 172 :=
  fun m hm _ => reps_172 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 173. -/
def basis173 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 4], [0, 0, 0, 9]]

/-- Representations of small integers by escalator 173, part 0. -/
def wit173_0 : List (ℕ × List ℤ) :=
  [(7, [0, 0, 0, -1]), (15, [0, -2, 0, -1]), (23, [-4, 0, 0, -1]), (31, [-4, -2, 0, -1]),
    (39, [-3, -1, -2, -2]), (47, [-3, -3, -2, -2]), (55, [-6, -2, -2, -1]), (71, [-8, 0, 0, -1]),
    (79, [-8, -2, 0, -1]), (87, [-7, -3, -2, -2]), (95, [-7, -3, 0, -2]), (103, [-8, -4, 0, -1]),
    (111, [-9, -1, -2, -2]), (119, [-10, -2, -2, -1]), (127, [-9, -3, 0, -2]),
    (143, [-9, -5, -2, -2]), (151, [-12, 0, 0, -1]), (159, [-12, -2, 0, -1]),
    (167, [-11, -3, 0, -2]), (183, [-12, -4, 0, -1]), (191, [-11, -3, -4, -2]),
    (199, [-13, -1, -2, -2]), (215, [-14, -2, -2, -1]), (223, [-12, -6, 0, -1]),
    (231, [-14, -4, -2, -1]), (239, [-13, -3, -4, -2]), (247, [-14, -4, -2, 1]),
    (255, [-15, -1, -2, -2]), (263, [-16, 0, 0, -1]), (271, [-16, -2, 0, -1]),
    (287, [-15, -5, -2, -2]), (295, [-16, -4, 0, -1])]

/-- Representations of small integers by escalator 173, part 1. -/
def wit173_1 : List (ℕ × List ℤ) :=
  [(303, [-15, -5, 0, -2]), (311, [-15, -5, -4, -2]), (319, [-17, -1, -2, -2]),
    (327, [-17, -3, -2, -2]), (335, [-17, -3, 0, -2]), (343, [-18, -2, -2, -1]),
    (359, [-18, -4, -2, -1]), (367, [-17, -5, 0, -2]), (383, [-18, -2, -2, -3]),
    (391, [-19, -1, -2, -2]), (399, [-19, -3, -2, -2]), (407, [-20, 0, 0, -1]),
    (415, [-20, -2, 0, -1]), (431, [-19, -3, -4, -2]), (439, [-20, -4, 0, -1]),
    (447, [-19, -5, -4, -2]), (455, [-19, -5, -2, 2]), (463, [-20, -2, -4, -1]),
    (471, [-21, -1, -2, -2]), (479, [-21, -3, -2, -2]), (487, [-21, -3, 0, -2]),
    (607, [-23, -5, 0, -2]), (735, [-26, -2, -2, -3]), (863, [-28, -6, 0, -1]),
    (943, [-29, -7, -2, -2]), (991, [-31, -1, -2, -2]), (1119, [-33, -1, -2, -2]),
    (1247, [-33, -9, -2, -2]), (1455, [-37, -5, -4, -2]), (1631, [-37, -11, -2, 2]),
    (1759, [-41, -5, 0, -2]), (1887, [-43, -3, -2, -2])]

/-- Representations of small integers by escalator 173, part 2. -/
def wit173_2 : List (ℕ × List ℤ) :=
  [(1967, [-43, -7, -4, -2])]

/-- Representations of small integers by escalator 173. -/
def wit173 : List (ℕ × List ℤ) :=
  wit173_0 ++ wit173_1 ++ wit173_2

/-- Escalator 173 represents every positive integer. -/
theorem reps_173 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_173) m :=
  reps_of_certOK (B := basis173) (e := 4) (d := 495) (K := 2) (S := 3) (b := 15)
    (n₀ := 1980) (t := 0) (W := wit173) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_173 (hT : TernaryFacts) : ClassOK 173 :=
  fun m hm _ => reps_173 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 174. -/
def basis174 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 2], [0, 0, 0, 9]]

/-- Representations of small integers by escalator 174, part 0. -/
def wit174_0 : List (ℕ × List ℤ) :=
  [(7, [0, 0, 0, -1]), (15, [-1, -2, -1, -1]), (23, [-4, 0, 0, -1]), (31, [-4, -2, 0, -1]),
    (39, [-5, -2, -1, -1]), (47, [-5, -3, -1, -1]), (55, [-5, -1, 0, -2]), (71, [-8, 0, 0, -1]),
    (79, [-8, -2, 0, -1]), (87, [-8, -2, -2, -1]), (95, [-9, -2, -1, -1]), (103, [-9, -3, -1, -1]),
    (111, [-9, -1, 0, -2]), (119, [-9, -4, -1, 1]), (127, [-9, -3, -3, -1]),
    (143, [-11, -3, -1, -1]), (151, [-12, 0, 0, -1]), (159, [-12, -2, 0, -1]),
    (167, [-12, -2, -2, -1]), (183, [-13, -2, -1, -1]), (191, [-13, -3, -1, -1]),
    (199, [-13, -1, 0, -2]), (215, [-13, -3, -3, -1]), (223, [-13, -5, -1, 1]),
    (231, [-13, -3, -2, 2]), (239, [-15, -2, -1, -1]), (247, [-15, -3, -1, -1]),
    (255, [-15, -1, 0, -2]), (263, [-16, 0, 0, -1]), (271, [-16, -2, 0, -1]),
    (287, [-16, -2, -2, 1]), (295, [-16, -4, -2, -1])]

/-- Representations of small integers by escalator 174, part 1. -/
def wit174_1 : List (ℕ × List ℤ) :=
  [(303, [-17, -2, -1, -1]), (311, [-17, -3, -1, -1]), (319, [-17, -1, 0, -2]),
    (327, [-17, -4, -1, 1]), (335, [-17, -3, -3, -1]), (343, [-17, -5, -1, 1]),
    (359, [-17, -6, -1, -1]), (367, [-17, -5, -3, 1]), (383, [-19, -3, -1, -1]),
    (391, [-19, -1, 0, -2]), (399, [-19, -4, -1, 1]), (407, [-20, 0, 0, -1]),
    (415, [-20, -2, 0, -1]), (431, [-20, -2, -2, 1]), (439, [-20, -4, -2, -1]),
    (447, [-20, -4, -2, 1]), (455, [-21, -2, -1, -1]), (463, [-21, -3, -1, -1]),
    (471, [-21, -1, 0, -2]), (479, [-21, -4, -1, 1]), (487, [-21, -3, -3, -1]),
    (503, [-21, -3, -2, 2]), (511, [-21, -6, -1, -1]), (519, [-21, -5, -3, 1]),
    (527, [-21, -5, -2, 2]), (535, [-21, -7, -1, -1]), (543, [-23, -2, -1, -1])]

/-- Representations of small integers by escalator 174. -/
def wit174 : List (ℕ × List ℤ) :=
  wit174_0 ++ wit174_1

/-- Escalator 174 represents every positive integer. -/
theorem reps_174 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_174) m :=
  reps_of_certOK (B := basis174) (e := 4) (d := 549) (K := 1) (S := 2) (b := 14)
    (n₀ := 549) (t := 0) (W := wit174) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_174 (hT : TernaryFacts) : ClassOK 174 :=
  fun m hm _ => reps_174 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 175. -/
def basis175 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 175. -/
def wit175 : List (ℕ × List ℤ) :=
  []

/-- Escalator 175 represents every positive integer. -/
theorem reps_175 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_175) m :=
  reps_of_certOK (B := basis175) (e := 4) (d := 7) (K := 2) (S := 3) (b := 9)
    (n₀ := 28) (t := 0) (W := wit175) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_175 (hT : TernaryFacts) : ClassOK 175 :=
  fun m hm _ => reps_175 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 176. -/
def basis176 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, -1, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 176. -/
def wit176 : List (ℕ × List ℤ) :=
  []

/-- Escalator 176 represents every positive integer. -/
theorem reps_176 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_176) m :=
  reps_of_certOK (B := basis176) (e := 2) (d := 6) (K := 1) (S := 2) (b := 4)
    (n₀ := 6) (t := 0) (W := wit176) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_176 (hT : TernaryFacts) : ClassOK 176 :=
  fun m hm _ => reps_176 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 177. -/
def basis177 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 2], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 177, part 0. -/
def wit177_0 : List (ℕ × List ℤ) :=
  [(5, [0, 0, 0, -1]), (30, [-5, 0, 0, -1]), (55, [-7, -1, -1, -1]), (70, [-8, -1, -1, -1]),
    (95, [-9, -2, -1, 1]), (105, [-10, 0, 0, -1]), (145, [-11, -2, -2, -2]),
    (170, [-12, -3, -3, -1]), (195, [-13, -3, -3, -1]), (245, [-15, 0, 0, -2]),
    (295, [-17, -1, -1, -1]), (345, [-18, -2, -2, 1]), (370, [-18, -5, -3, -1]),
    (395, [-19, -4, -3, -1]), (445, [-20, -4, -4, -1])]

/-- Representations of small integers by escalator 177. -/
def wit177 : List (ℕ × List ℤ) :=
  wit177_0

/-- Escalator 177 represents every positive integer. -/
theorem reps_177 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_177) m :=
  reps_of_certOK (B := basis177) (e := 2) (d := 115) (K := 2) (S := 3) (b := 6)
    (n₀ := 460) (t := 0) (W := wit177) hT.reps_1_23 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_177 (hT : TernaryFacts) : ClassOK 177 :=
  fun m hm _ => reps_177 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 178. -/
def basis178 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 4], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 178, part 0. -/
def wit178_0 : List (ℕ × List ℤ) :=
  [(10, [-2, -1, 0, -1]), (15, [-3, -1, 0, -1]), (35, [-5, -2, 0, -1]), (65, [-5, -4, 0, -2]),
    (85, [-8, -2, -1, -2]), (110, [-10, -2, 0, -1]), (115, [-10, -1, 1, -1]),
    (165, [-12, -2, -1, -2]), (185, [-10, -6, 1, -2]), (190, [-13, -2, -1, -2]),
    (210, [-12, -6, 0, -1]), (215, [-14, -3, -1, -1]), (235, [-15, -2, 0, -1]),
    (265, [-15, -4, 0, -2]), (285, [-15, -2, 2, -2]), (290, [-16, -3, -2, -2]),
    (310, [-17, -2, -1, -2]), (335, [-18, -2, -1, -1]), (365, [-17, -6, -2, -2]),
    (385, [-19, -2, 0, -2]), (390, [-18, -6, 0, -1]), (410, [-20, -2, 0, -1]),
    (415, [-20, -1, 1, -1]), (435, [-20, -1, 1, -2]), (465, [-21, -2, 0, -2]),
    (485, [-21, -4, -2, -2]), (510, [-22, -1, -2, -2]), (535, [-23, -1, 0, -1]),
    (610, [-24, -3, -2, -2]), (635, [-25, -2, 0, -1]), (685, [-25, -2, 2, -2]),
    (710, [-26, -3, -2, -2])]

/-- Representations of small integers by escalator 178, part 1. -/
def wit178_1 : List (ℕ × List ℤ) :=
  [(735, [-27, -1, 0, -1]), (785, [-26, -6, -1, -4]), (835, [-28, -5, -1, -2]),
    (885, [-29, -4, -2, -2]), (910, [-30, -2, 0, -1]), (935, [-30, -1, 1, -2]),
    (985, [-31, -2, 0, -2]), (1010, [-30, -7, 0, -3]), (1085, [-32, -4, -3, -2]),
    (1110, [-33, -2, -1, -2]), (1135, [-33, -5, 0, -1]), (1185, [-33, -4, 0, -4]),
    (1210, [-34, -5, 0, -2]), (1235, [-35, -2, 0, -1]), (1285, [-35, -2, 2, -2]),
    (1310, [-35, -6, 1, -2]), (1335, [-36, -4, 1, -1]), (1385, [-35, -8, 0, -4]),
    (1410, [-36, -3, 4, -1]), (1435, [-37, -6, 0, -1]), (1510, [-38, -6, 0, -1]),
    (1535, [-38, -7, -1, -2]), (1585, [-38, -8, -3, -2]), (1610, [-40, -2, 0, -1]),
    (1635, [-40, -1, 1, -2]), (1685, [-40, -6, 1, -2]), (1735, [-41, -5, 0, -2]),
    (1785, [-42, -2, -1, -2]), (1810, [-42, -5, 0, -1]), (1835, [-42, -4, -3, -3])]

/-- Representations of small integers by escalator 178. -/
def wit178 : List (ℕ × List ℤ) :=
  wit178_0 ++ wit178_1

/-- Escalator 178 represents every positive integer. -/
theorem reps_178 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_178) m :=
  reps_of_certOK (B := basis178) (e := 2) (d := 470) (K := 2) (S := 3) (b := 7)
    (n₀ := 1880) (t := 0) (W := wit178) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_178 (hT : TernaryFacts) : ClassOK 178 :=
  fun m hm _ => reps_178 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 179. -/
def basis179 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -1], [0, 0, 0, -11], [0, 0, -1, -2]]

/-- Representations of small integers by escalator 179, part 0. -/
def wit179_0 : List (ℕ × List ℤ) :=
  [(5, [0, 0, -1, 0]), (13, [-2, -1, -1, -1]), (21, [-4, 0, -1, 0]), (29, [-4, -2, -1, -1]),
    (37, [-4, -3, -1, -1]), (53, [-6, -2, 1, -1]), (61, [-6, -3, 1, -1]), (69, [-8, 0, -1, 0]),
    (77, [-8, -2, -1, -1]), (85, [-8, -3, -1, -1]), (93, [-6, -3, -3, -1]), (101, [-9, 0, -2, 0]),
    (109, [-10, -1, -1, -1]), (133, [-10, -4, -1, -1]), (141, [-11, 0, -2, 0]),
    (149, [-12, 0, -1, 0]), (157, [-12, -2, -1, -1]), (165, [-12, -3, -1, -1]),
    (173, [-11, -4, -2, -2]), (181, [-12, -4, -1, 0]), (197, [-13, -2, -2, 0]),
    (205, [-14, -1, -1, -1]), (213, [-14, -2, 1, -1]), (221, [-14, -3, 1, -1]),
    (229, [-14, -4, -1, -1]), (237, [-14, -4, -1, -2]), (245, [-15, 0, -2, 0]),
    (253, [-15, -2, -2, 0]), (269, [-16, -2, -1, -1]), (277, [-16, -3, -1, -1]),
    (285, [-14, -6, -1, -3]), (293, [-16, -4, -1, 0])]

/-- Representations of small integers by escalator 179, part 1. -/
def wit179_1 : List (ℕ × List ℤ) :=
  [(301, [-16, -1, -3, -1]), (309, [-17, 0, -2, 0]), (317, [-17, -2, -2, 0]),
    (341, [-18, -2, 1, -1]), (349, [-18, -3, 1, -1]), (357, [-18, -4, -1, -1]),
    (365, [-18, -4, -1, -2]), (373, [-18, -5, -1, -1]), (381, [-19, 0, -2, 0]),
    (389, [-19, -2, -2, 0]), (397, [-19, -2, -2, -2]), (413, [-20, -2, -1, -1]),
    (421, [-20, -3, -1, -1]), (429, [-19, -4, 2, -2]), (437, [-20, -4, -1, 0]),
    (445, [-20, -1, -3, -1]), (453, [-20, -5, 1, -1]), (461, [-21, 0, -2, 0]),
    (469, [-21, -2, -2, 0]), (485, [-20, -5, -3, -1]), (493, [-22, -1, -1, -1]),
    (501, [-22, -2, 1, -1]), (509, [-22, -3, 1, -1]), (517, [-22, -4, -1, -1]),
    (533, [-22, -5, -1, -1]), (541, [-22, -3, -3, -1]), (557, [-23, -2, -2, 0]),
    (565, [-23, -2, -2, -2]), (573, [-22, -6, -1, -3]), (581, [-24, 0, -1, 0])]

/-- Representations of small integers by escalator 179. -/
def wit179 : List (ℕ × List ℤ) :=
  wit179_0 ++ wit179_1

/-- Escalator 179 represents every positive integer. -/
theorem reps_179 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_179) m :=
  reps_of_certOK (B := basis179) (e := 4) (d := 583) (K := 1) (S := 2) (b := 14)
    (n₀ := 583) (t := 0) (W := wit179) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_179 (hT : TernaryFacts) : ClassOK 179 :=
  fun m hm _ => reps_179 hT m hm

theorem classOK_of_lt_08 (hT : TernaryFacts) {j : ℕ} (h₁ : 160 ≤ j) (h₂ : j < 180)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_160 hT
  · exact classOK_161 hT
  · exact classOK_162 hT
  · exact classOK_163 hT
  · exact classOK_164 hT
  · exact classOK_165 hT
  · exact classOK_166 hT
  · exact classOK_167 hT
  · exact classOK_168 hT
  · exact classOK_169 hT
  · exact classOK_170 hT
  · exact classOK_171 hT
  · exact classOK_172 hT
  · exact classOK_173 hT
  · exact classOK_174 hT
  · exact classOK_175 hT
  · exact classOK_176 hT
  · exact classOK_177 hT
  · exact classOK_178 hT
  · exact classOK_179 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
