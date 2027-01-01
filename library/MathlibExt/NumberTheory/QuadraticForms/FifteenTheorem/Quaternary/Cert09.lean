/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 180 to 199

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 180 to 199, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 180. -/
def basis180 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 180. -/
def wit180 : List (ℕ × List ℤ) :=
  []

/-- Escalator 180 represents every positive integer. -/
theorem reps_180 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_180) m :=
  reps_of_certOK (B := basis180) (e := 4) (d := 5) (K := 2) (S := 3) (b := 9)
    (n₀ := 20) (t := 0) (W := wit180) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_180 (hT : TernaryFacts) : ClassOK 180 :=
  fun m hm _ => reps_180 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 181. -/
def basis181 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, -1], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 181, part 0. -/
def wit181_0 : List (ℕ × List ℤ) :=
  [(5, [0, 0, -1, 0]), (13, [0, -2, -1, 0])]

/-- Representations of small integers by escalator 181. -/
def wit181 : List (ℕ × List ℤ) :=
  wit181_0

/-- Escalator 181 represents every positive integer. -/
theorem reps_181 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_181) m :=
  reps_of_certOK (B := basis181) (e := 4) (d := 14) (K := 1) (S := 2) (b := 8)
    (n₀ := 14) (t := 0) (W := wit181) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_181 (hT : TernaryFacts) : ClassOK 181 :=
  fun m hm _ => reps_181 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 182. -/
def basis182 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -3], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 182, part 0. -/
def wit182_0 : List (ℕ × List ℤ) :=
  [(5, [0, 0, -1, 0]), (13, [-2, -1, -1, -1]), (21, [-4, 0, -1, 0]), (29, [-4, -2, -1, 0]),
    (37, [-4, 0, -1, -2])]

/-- Representations of small integers by escalator 182. -/
def wit182 : List (ℕ × List ℤ) :=
  wit182_0

/-- Escalator 182 represents every positive integer. -/
theorem reps_182 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_182) m :=
  reps_of_certOK (B := basis182) (e := 4) (d := 39) (K := 1) (S := 2) (b := 10)
    (n₀ := 39) (t := 0) (W := wit182) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_182 (hT : TernaryFacts) : ClassOK 182 :=
  fun m hm _ => reps_182 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 183. -/
def basis183 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -6], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 183, part 0. -/
def wit183_0 : List (ℕ × List ℤ) :=
  [(5, [0, 0, -1, 0]), (13, [-2, 0, -1, -1]), (21, [-4, 0, -1, 0]), (29, [-4, -2, -1, 0]),
    (37, [-4, -2, -1, 1]), (53, [-6, -2, -1, -1]), (61, [-6, 0, -1, -2]), (69, [-8, 0, -1, 0]),
    (77, [-8, -2, -1, 0]), (85, [-8, -2, -1, 1]), (93, [-7, -2, -2, -2]), (101, [-9, 0, -2, 0]),
    (109, [-10, 0, -1, -1]), (133, [-10, -2, -1, -2]), (141, [-11, 0, -2, 0]),
    (149, [-12, 0, -1, 0]), (157, [-12, -2, -1, 0]), (165, [-12, -2, -1, 1]),
    (173, [-11, -4, -2, 0])]

/-- Representations of small integers by escalator 183. -/
def wit183 : List (ℕ × List ℤ) :=
  wit183_0

/-- Escalator 183 represents every positive integer. -/
theorem reps_183 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_183) m :=
  reps_of_certOK (B := basis183) (e := 4) (d := 174) (K := 1) (S := 2) (b := 12)
    (n₀ := 174) (t := 0) (W := wit183) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_183 (hT : TernaryFacts) : ClassOK 183 :=
  fun m hm _ => reps_183 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 184. -/
def basis184 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 184. -/
def wit184 : List (ℕ × List ℤ) :=
  []

/-- Escalator 184 represents every positive integer. -/
theorem reps_184 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_184) m :=
  reps_of_certOK (B := basis184) (e := 2) (d := 6) (K := 1) (S := 2) (b := 4)
    (n₀ := 6) (t := 0) (W := wit184) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_184 (hT : TernaryFacts) : ClassOK 184 :=
  fun m hm _ => reps_184 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 185. -/
def basis185 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 2], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 185, part 0. -/
def wit185_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (15, [0, -2, 0, -1]), (35, [-5, -1, -1, -1]), (65, [-7, -2, -1, -1]),
    (85, [-8, -1, -2, -1]), (110, [-10, -1, -1, -1]), (115, [-10, -2, 0, -1]),
    (165, [-12, -1, -2, -1]), (190, [-13, -1, -2, -1]), (215, [-14, 0, -2, -1]),
    (265, [-16, -1, 0, -1]), (290, [-16, -3, -1, 1]), (365, [-18, 0, -1, 2]),
    (390, [-18, -5, -1, 1]), (415, [-20, -2, 0, -1]), (465, [-21, -2, -1, 1]),
    (490, [-21, -2, -1, 2]), (515, [-21, -3, -1, -3]), (565, [-23, -2, 0, -2]),
    (590, [-23, -1, -2, -3]), (615, [-24, -4, 0, -1])]

/-- Representations of small integers by escalator 185. -/
def wit185 : List (ℕ × List ℤ) :=
  wit185_0

/-- Escalator 185 represents every positive integer. -/
theorem reps_185 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_185) m :=
  reps_of_certOK (B := basis185) (e := 2) (d := 155) (K := 2) (S := 3) (b := 6)
    (n₀ := 620) (t := 0) (W := wit185) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_185 (hT : TernaryFacts) : ClassOK 185 :=
  fun m hm _ => reps_185 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 186. -/
def basis186 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 186, part 0. -/
def wit186_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (15, [-1, 0, -1, 1]), (35, [-5, 0, -1, -1]), (65, [-7, -1, -1, 1]),
    (85, [-7, -2, 0, -2]), (110, [-10, 0, -1, -1]), (115, [-10, -2, 0, -1]),
    (165, [-10, -1, 0, -3]), (185, [-13, -1, -1, 1]), (210, [-14, 0, -1, 1]),
    (235, [-15, 0, -1, -1]), (285, [-16, 0, -1, -2]), (310, [-16, -2, -3, -1]),
    (335, [-17, -4, -1, 1]), (385, [-18, -4, -1, -2]), (410, [-20, 0, -1, -1]),
    (435, [-19, -3, -2, 2]), (485, [-20, 0, -3, 2]), (510, [-21, -4, -1, 2]),
    (535, [-21, -4, -1, -3]), (610, [-23, -5, -2, 1]), (635, [-25, 0, -1, -1])]

/-- Representations of small integers by escalator 186. -/
def wit186 : List (ℕ × List ℤ) :=
  wit186_0

/-- Escalator 186 represents every positive integer. -/
theorem reps_186 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_186) m :=
  reps_of_certOK (B := basis186) (e := 2) (d := 170) (K := 2) (S := 3) (b := 7)
    (n₀ := 680) (t := 0) (W := wit186) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_186 (hT : TernaryFacts) : ClassOK 186 :=
  fun m hm _ => reps_186 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 187. -/
def basis187 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 187. -/
def wit187 : List (ℕ × List ℤ) :=
  []

/-- Escalator 187 represents every positive integer. -/
theorem reps_187 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_187) m :=
  reps_of_certOK (B := basis187) (e := 2) (d := 7) (K := 1) (S := 2) (b := 4)
    (n₀ := 7) (t := 0) (W := wit187) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_187 (hT : TernaryFacts) : ClassOK 187 :=
  fun m hm _ => reps_187 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 188. -/
def basis188 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 4], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 188, part 0. -/
def wit188_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, -1, -1]), (35, [-1, -1, -2, -2]), (60, [-6, -2, -2, -1]), (65, [-6, -3, 1, -1]),
    (85, [-8, -3, -1, -1]), (110, [-9, -3, 1, -1]), (115, [-9, -1, -2, -2]),
    (135, [-10, -3, -1, -2]), (165, [-12, -3, -1, -1]), (185, [-12, -4, 1, -1]),
    (190, [-13, -3, -1, -1]), (210, [-13, -4, 1, -1]), (215, [-10, -7, 1, -2]),
    (235, [-13, -5, -2, -2]), (265, [-16, -1, -1, -1]), (285, [-16, -3, 1, -1]),
    (290, [-16, -1, -2, -2]), (310, [-17, -3, -1, -1]), (335, [-15, -5, -4, -2]),
    (365, [-18, -4, 1, -1]), (375, [-18, -3, 1, -2]), (385, [-19, -2, -2, -1]),
    (390, [-19, -3, 1, -1]), (410, [-19, -5, -1, -1]), (415, [-17, -5, -2, -4]),
    (435, [-20, -3, -1, -2]), (465, [-21, -2, -2, -1]), (485, [-21, -4, -2, -1]),
    (490, [-21, -5, -1, -1]), (510, [-21, -6, -1, -1]), (515, [-21, -3, 2, -2]),
    (535, [-22, -3, 1, -2])]

/-- Representations of small integers by escalator 188, part 1. -/
def wit188_1 : List (ℕ × List ℤ) :=
  [(565, [-23, -2, -2, -2]), (590, [-23, -4, 1, -2]), (610, [-24, -1, -2, -2]),
    (615, [-23, -3, -4, -2]), (635, [-24, -5, -1, -2]), (665, [-25, -2, 2, -1]),
    (685, [-26, -1, -1, -1]), (710, [-26, -1, -2, -2]), (735, [-26, -5, -1, -2]),
    (785, [-26, -5, 1, -3]), (835, [-28, -3, 1, -2]), (885, [-29, -4, -2, -1]),
    (910, [-29, -6, -1, -1]), (935, [-30, -3, -1, -2]), (985, [-31, -2, -2, -1]),
    (1010, [-31, -5, -1, -1]), (1085, [-32, -4, 1, -2]), (1110, [-33, -3, -1, -1]),
    (1135, [-32, -3, -1, -4]), (1185, [-34, -3, 1, -1]), (1210, [-33, -8, -1, -1]),
    (1235, [-31, -7, -2, -6]), (1285, [-35, -5, -2, -1]), (1310, [-35, -5, -1, -3]),
    (1335, [-35, -5, -4, -2]), (1385, [-36, -4, -3, -3]), (1410, [-37, -4, 1, -1]),
    (1435, [-37, -5, -2, -2]), (1510, [-38, -5, -2, -2]), (1535, [-36, -9, 1, -4]),
    (1585, [-39, -2, -2, -3]), (1610, [-39, -4, -3, -3])]

/-- Representations of small integers by escalator 188, part 2. -/
def wit188_2 : List (ℕ × List ℤ) :=
  [(1635, [-40, -3, -1, -2]), (1685, [-40, -5, -1, -3]), (1735, [-40, -5, -3, -4]),
    (1785, [-42, -3, -1, -1]), (1810, [-41, -8, 1, -1]), (1835, [-41, -5, -4, -4]),
    (1885, [-43, -2, -2, -2]), (1910, [-43, -4, 1, -2]), (1985, [-44, -5, -1, -1]),
    (2010, [-44, -3, 2, -2]), (2035, [-44, -7, -1, -2]), (2085, [-45, -5, -2, -1]),
    (2110, [-45, -5, -1, -3]), (2135, [-45, -5, -4, -2]), (2185, [-46, -6, -1, -1]),
    (2210, [-45, -9, -3, -1]), (2235, [-46, -3, -3, -4]), (2285, [-47, -5, 2, -1]),
    (2310, [-47, -7, 1, -1]), (2335, [-47, -5, -2, -4]), (2410, [-49, -1, -1, -1]),
    (2435, [-49, -1, -2, -2]), (2485, [-49, -6, -2, -2]), (2510, [-49, -5, 1, -3]),
    (2535, [-50, -3, -1, -2]), (2585, [-50, -5, -1, -3]), (2635, [-51, -1, -2, -2])]

/-- Representations of small integers by escalator 188. -/
def wit188 : List (ℕ × List ℤ) :=
  wit188_0 ++ wit188_1 ++ wit188_2

/-- Escalator 188 represents every positive integer except 15. -/
theorem reps_188 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) (ht : m ≠ 15) :
    Represents (ofList 4 escalator4_188) m :=
  reps_of_certOK (B := basis188) (e := 2) (d := 670) (K := 2) (S := 3) (b := 7)
    (n₀ := 2680) (t := 15) (W := wit188) hT.reps_125 (by decide +kernel) m hm
    ht

theorem classOK_188 (hT : TernaryFacts) : ClassOK 188 :=
  fun m hm h => reps_188 hT m hm (h (188, 15) (by decide) rfl)

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 189. -/
def basis189 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 4], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 189, part 0. -/
def wit189_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (15, [-1, -2, -1, -1]), (35, [-5, -1, -1, -1]), (65, [-5, -2, -2, -2]),
    (85, [-8, -3, 0, -1]), (110, [-10, -1, -1, -1]), (115, [-9, -4, -1, -1]),
    (165, [-12, -3, 0, -1]), (185, [-12, -2, 2, -1]), (190, [-13, -3, 0, -1]),
    (210, [-14, -2, -1, -1]), (215, [-13, -3, -2, -2]), (235, [-15, -1, -1, -1]),
    (265, [-16, -1, 0, -1]), (285, [-14, -4, 0, -3]), (290, [-16, -4, -1, -1]),
    (310, [-17, -3, 0, -1]), (335, [-17, -3, -2, -2]), (365, [-18, -2, 2, -1]),
    (385, [-18, -5, -2, -1]), (390, [-18, -5, 0, -2]), (410, [-20, -1, -1, -1]),
    (415, [-19, -3, -3, -1]), (435, [-19, -3, -1, -3]), (465, [-20, -4, 1, -2]),
    (485, [-20, -4, -2, -3]), (490, [-21, -5, 0, -1]), (510, [-21, -6, 0, -1]),
    (515, [-22, -1, -1, -2]), (535, [-21, -7, -1, -1]), (565, [-23, -2, 0, -2]),
    (590, [-24, -2, -1, -1])]

/-- Representations of small integers by escalator 189, part 1. -/
def wit189_1 : List (ℕ × List ℤ) :=
  [(610, [-24, -4, -1, -1]), (615, [-24, -3, -1, -2]), (635, [-25, -1, -1, -1]),
    (665, [-25, -2, -2, -2]), (685, [-26, -1, 0, -1]), (690, [-26, -2, -1, -1]),
    (710, [-26, -4, -1, -1]), (715, [-26, -3, -1, -2]), (735, [-25, -7, -2, -2]),
    (785, [-27, -4, -2, -2]), (835, [-27, -7, 0, -2]), (885, [-28, -5, 0, -3]),
    (910, [-30, -1, -1, -1]), (935, [-29, -7, -1, -1]), (985, [-30, -4, -2, -3]),
    (1010, [-31, -5, 0, -1]), (1085, [-32, -5, -2, -1]), (1110, [-33, -3, 0, -1]),
    (1135, [-33, -3, -2, -2]), (1185, [-32, -8, 0, -3]), (1210, [-34, -3, -3, -1]),
    (1235, [-35, -1, -1, -1]), (1285, [-34, -8, -1, -2]), (1310, [-36, -2, -1, -1]),
    (1335, [-36, -3, -1, -2]), (1385, [-36, -4, 0, -3]), (1410, [-37, -2, 2, -1]),
    (1435, [-37, -5, 0, -2]), (1510, [-38, -5, 0, -2]), (1535, [-39, -2, -1, -1]),
    (1585, [-38, -4, -3, -4]), (1610, [-40, -1, -1, -1])]

/-- Representations of small integers by escalator 189, part 2. -/
def wit189_2 : List (ℕ × List ℤ) :=
  [(1635, [-39, -5, -4, -2]), (1685, [-40, -4, -2, -3]), (1735, [-41, -3, -3, -1]),
    (1785, [-42, -3, 0, -1]), (1810, [-42, -3, -2, -2]), (1835, [-41, -9, -1, -1]),
    (1885, [-43, -2, 0, -2]), (1910, [-43, -5, -2, -1]), (1985, [-44, -5, 0, -1]),
    (2010, [-44, -3, -1, -3]), (2035, [-45, -1, -1, -1]), (2085, [-44, -8, 2, -1]),
    (2110, [-45, -4, -2, -3]), (2135, [-45, -7, -2, -2]), (2185, [-46, -6, 0, -1]),
    (2210, [-46, -7, -1, -1]), (2235, [-46, -7, 1, -2]), (2285, [-46, -7, -4, -3]),
    (2310, [-47, -5, 0, -3]), (2335, [-48, -1, -1, -2]), (2410, [-49, -1, 0, -1]),
    (2435, [-49, -4, -1, -1]), (2485, [-49, -6, 0, -2]), (2510, [-50, -1, -1, -1]),
    (2535, [-49, -6, 1, -3]), (2585, [-50, -4, -2, -3]), (2635, [-51, -4, -1, -1]),
    (2685, [-51, -6, 0, -2]), (2710, [-51, -2, -4, -3]), (2735, [-52, -1, -1, -2]),
    (2785, [-52, -6, -2, -1]), (2810, [-52, -7, 0, -2])]

/-- Representations of small integers by escalator 189, part 3. -/
def wit189_3 : List (ℕ × List ℤ) :=
  [(2885, [-52, -9, 2, -1]), (2910, [-53, -5, 0, -3]), (2935, [-53, -7, -3, -1]),
    (2985, [-54, -6, 0, -1]), (3010, [-54, -7, -1, -1]), (3035, [-55, -1, -1, -1])]

/-- Representations of small integers by escalator 189. -/
def wit189 : List (ℕ × List ℤ) :=
  wit189_0 ++ wit189_1 ++ wit189_2 ++ wit189_3

/-- Escalator 189 represents every positive integer. -/
theorem reps_189 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_189) m :=
  reps_of_certOK (B := basis189) (e := 2) (d := 770) (K := 2) (S := 3) (b := 7)
    (n₀ := 3080) (t := 0) (W := wit189) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_189 (hT : TernaryFacts) : ClassOK 189 :=
  fun m hm _ => reps_189 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 190. -/
def basis190 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 2], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 190, part 0. -/
def wit190_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (35, [-1, -1, 0, -2]), (60, [-6, -3, -1, -1]), (65, [-7, -2, -1, -1]),
    (85, [-8, -3, 0, -1]), (110, [-9, -2, -2, -1]), (115, [-9, -1, 0, -2]),
    (135, [-10, -1, -1, -2]), (165, [-12, -3, 0, -1]), (185, [-13, -2, -1, -1]),
    (190, [-13, -3, 0, -1]), (210, [-12, -5, 0, -2]), (215, [-13, -1, -2, -2]),
    (235, [-13, -5, 0, -2]), (265, [-16, -1, 0, -1]), (285, [-16, -2, -2, -1]),
    (290, [-16, -1, 0, -2]), (310, [-17, -3, 0, -1]), (335, [-17, -1, -2, -2]),
    (365, [-17, -6, 1, -1]), (375, [-18, -3, 1, -2]), (385, [-19, -3, -1, -1]),
    (390, [-19, -2, -2, -1]), (410, [-19, -5, 0, -1]), (415, [-19, -3, -2, -2]),
    (435, [-20, -1, -1, -2]), (465, [-21, -3, -1, -1]), (485, [-20, -6, -2, -1]),
    (490, [-21, -5, 0, -1]), (510, [-21, -6, 0, -1]), (515, [-20, -7, 1, -2]),
    (535, [-22, -3, 1, -2])]

/-- Representations of small integers by escalator 190, part 1. -/
def wit190_1 : List (ℕ × List ℤ) :=
  [(565, [-23, -4, -1, -1]), (590, [-23, -4, 1, -2]), (610, [-24, -1, 0, -2]),
    (615, [-21, -9, -2, -2]), (635, [-23, -7, 0, -2]), (665, [-25, -4, 1, -1]),
    (685, [-26, -1, 0, -1]), (690, [-25, -5, -2, -1]), (710, [-26, -1, 0, -2]),
    (715, [-24, -7, -3, -2]), (735, [-24, -3, -3, -4]), (785, [-27, -5, 1, -1]),
    (790, [-27, -4, 1, -2]), (815, [-26, -7, -3, -2]), (865, [-29, -3, -1, -1]),
    (890, [-29, -5, 0, -1]), (915, [-27, -7, 0, -4]), (965, [-30, -5, -2, -1]),
    (1015, [-31, -3, -2, -2]), (1065, [-31, -2, -3, -3]), (1090, [-32, -5, 0, -2]),
    (1115, [-32, -1, 3, -2]), (1165, [-34, -1, 0, -1]), (1190, [-34, -1, 0, -2]),
    (1265, [-35, -4, 1, -1]), (1290, [-35, -5, -2, -1]), (1315, [-34, -3, -3, -4]),
    (1365, [-36, -6, 0, -1]), (1390, [-37, -3, 0, -1]), (1415, [-37, -1, -2, -2]),
    (1465, [-38, -3, 0, -1]), (1490, [-38, -1, -2, -2])]

/-- Representations of small integers by escalator 190, part 2. -/
def wit190_2 : List (ℕ × List ℤ) :=
  [(1515, [-36, -9, 3, -2]), (1565, [-38, -8, 0, -1]), (1590, [-39, -6, 0, -1]),
    (1615, [-39, -5, 2, -2]), (1690, [-41, -1, 0, -1]), (1715, [-41, -1, 0, -2]),
    (1765, [-41, -6, 0, -2]), (1790, [-41, -7, -2, -1]), (1815, [-42, -3, 1, -2]),
    (1865, [-43, -2, -1, -1]), (1915, [-43, -5, 0, -2]), (1965, [-44, -2, -2, -1]),
    (1990, [-44, -3, -2, -2]), (2015, [-42, -7, 5, -2]), (2065, [-45, -4, 1, -1]),
    (2090, [-45, -5, -2, -1]), (2165, [-46, -5, 0, -1]), (2190, [-45, -8, -3, -2]),
    (2215, [-46, -5, -3, -2]), (2265, [-47, -5, 1, -1]), (2290, [-47, -3, 0, -3]),
    (2315, [-47, -7, 0, -2]), (2365, [-48, -4, 1, -2]), (2390, [-47, -7, 4, -1]),
    (2415, [-46, -3, -1, -6]), (2465, [-49, -4, -2, -2]), (2490, [-49, -4, 0, -3]),
    (2515, [-48, -7, -5, -2]), (2590, [-49, -10, 0, -1]), (2615, [-50, -7, 1, -2]),
    (2665, [-51, -4, -2, -2]), (2690, [-51, -4, 0, -3])]

/-- Representations of small integers by escalator 190, part 3. -/
def wit190_3 : List (ℕ × List ℤ) :=
  [(2715, [-49, -5, 0, -6]), (2765, [-52, -4, 1, -2]), (2815, [-50, -3, -3, -6]),
    (2865, [-53, -5, 1, -1]), (2890, [-53, -3, 0, -3]), (2915, [-53, -7, 0, -2]),
    (2965, [-54, -5, 0, -1]), (2990, [-53, -7, 4, -1]), (3065, [-55, -4, 1, -1]),
    (3090, [-55, -5, -2, -1]), (3115, [-54, -7, 1, -4]), (3165, [-56, -2, -2, -1]),
    (3190, [-56, -3, -2, -2]), (3215, [-55, -9, 2, -2]), (3265, [-57, -2, -1, -1]),
    (3290, [-56, -5, 0, -4]), (3315, [-57, -5, 0, -2])]

/-- Representations of small integers by escalator 190. -/
def wit190 : List (ℕ × List ℤ) :=
  wit190_0 ++ wit190_1 ++ wit190_2 ++ wit190_3

/-- Escalator 190 represents every positive integer except 15. -/
theorem reps_190 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) (ht : m ≠ 15) :
    Represents (ofList 4 escalator4_190) m :=
  reps_of_certOK (B := basis190) (e := 2) (d := 830) (K := 2) (S := 3) (b := 8)
    (n₀ := 3320) (t := 15) (W := wit190) hT.reps_125 (by decide +kernel) m hm
    ht

theorem classOK_190 (hT : TernaryFacts) : ClassOK 190 :=
  fun m hm h => reps_190 hT m hm (h (190, 15) (by decide) rfl)

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 191. -/
def basis191 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 191, part 0. -/
def wit191_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (15, [-1, -1, -1, -1])]

/-- Representations of small integers by escalator 191. -/
def wit191 : List (ℕ × List ℤ) :=
  wit191_0

/-- Escalator 191 represents every positive integer. -/
theorem reps_191 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_191) m :=
  reps_of_certOK (B := basis191) (e := 2) (d := 34) (K := 1) (S := 2) (b := 5)
    (n₀ := 34) (t := 0) (W := wit191) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_191 (hT : TernaryFacts) : ClassOK 191 :=
  fun m hm _ => reps_191 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 192. -/
def basis192 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 2], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 192, part 0. -/
def wit192_0 : List (ℕ × List ℤ) :=
  [(10, [-1, 0, -1, -1]), (15, [-2, -1, -1, -1]), (35, [-5, -1, 0, -1]), (65, [-7, -2, 0, -1]),
    (85, [-7, 0, -2, -2]), (110, [-10, -1, 0, -1]), (115, [-9, -1, 0, -2]),
    (165, [-11, -2, -2, -2]), (190, [-10, -3, -4, -1]), (215, [-14, -1, -1, 1]),
    (265, [-16, 0, -1, -1]), (290, [-16, -1, 0, -2]), (365, [-18, -4, -1, -1]),
    (390, [-19, 0, -1, -2]), (415, [-19, -3, -2, -2]), (465, [-20, 0, -3, 1]),
    (490, [-21, -4, -1, 1]), (515, [-22, -1, -1, -2]), (565, [-23, 0, -2, -2]),
    (590, [-23, -4, -1, -2]), (615, [-23, -5, -2, -2]), (665, [-25, -4, 0, -1]),
    (690, [-25, 0, -3, 1]), (715, [-25, -3, -4, -1])]

/-- Representations of small integers by escalator 192. -/
def wit192 : List (ℕ × List ℤ) :=
  wit192_0

/-- Escalator 192 represents every positive integer. -/
theorem reps_192 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_192) m :=
  reps_of_certOK (B := basis192) (e := 2) (d := 180) (K := 2) (S := 3) (b := 7)
    (n₀ := 720) (t := 0) (W := wit192) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_192 (hT : TernaryFacts) : ClassOK 192 :=
  fun m hm _ => reps_192 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 193. -/
def basis193 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 2], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 193, part 0. -/
def wit193_0 : List (ℕ × List ℤ) :=
  [(10, [-1, 0, 0, -1]), (15, [-2, -1, 0, -1]), (35, [-5, 0, -1, -1]), (65, [-6, -2, -2, -1]),
    (85, [-8, 0, -2, -1]), (110, [-10, 0, -1, -1]), (115, [-8, -3, -1, -2]),
    (165, [-12, 0, -2, -1]), (185, [-12, -4, 0, -1]), (190, [-13, 0, -2, -1]),
    (215, [-12, -5, -2, -1]), (265, [-16, 0, 0, -1]), (290, [-15, -4, -1, -2]),
    (365, [-18, -4, 0, -1]), (390, [-19, -2, -2, -1]), (415, [-19, -3, 0, -2]),
    (465, [-20, -4, -1, -2]), (490, [-21, 0, -1, 2]), (515, [-21, -4, -3, -1]),
    (565, [-23, -3, -1, 1]), (590, [-22, -4, -1, -3]), (615, [-24, -3, -2, -1]),
    (665, [-25, 0, -2, -2]), (690, [-25, -4, -1, -2]), (715, [-26, -3, -2, -1]),
    (790, [-26, -6, -3, -1]), (815, [-27, -5, 0, -2])]

/-- Representations of small integers by escalator 193. -/
def wit193 : List (ℕ × List ℤ) :=
  wit193_0

/-- Escalator 193 represents every positive integer. -/
theorem reps_193 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_193) m :=
  reps_of_certOK (B := basis193) (e := 2) (d := 205) (K := 2) (S := 3) (b := 7)
    (n₀ := 820) (t := 0) (W := wit193) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_193 (hT : TernaryFacts) : ClassOK 193 :=
  fun m hm _ => reps_193 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 194. -/
def basis194 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 194, part 0. -/
def wit194_0 : List (ℕ × List ℤ) :=
  [(10, [-1, 0, 0, -1]), (15, [-2, -1, 0, -1]), (35, [-1, -3, -1, 1]), (65, [-7, 0, -1, 1]),
    (85, [-7, 0, 0, -2]), (110, [-4, -1, -1, 3]), (115, [-9, -3, -1, 1]), (165, [-11, -4, -1, -1]),
    (185, [-13, 0, -1, 1]), (190, [-11, -4, -1, -2]), (210, [-14, -1, -1, -1]),
    (215, [-12, -1, -3, -2]), (235, [-14, -1, -1, -2]), (285, [-15, 0, -3, 1]),
    (310, [-16, -3, 0, -2]), (335, [-18, -1, 0, -1]), (385, [-19, -2, -1, 1]),
    (410, [-18, -5, 0, -2]), (435, [-20, -1, -2, 1]), (485, [-21, -4, -1, -1]),
    (510, [-21, -4, -1, -2]), (535, [-22, -3, -2, 1]), (610, [-24, -3, -1, 1]),
    (635, [-24, -5, 0, -1]), (685, [-26, 0, 0, -1]), (710, [-26, -3, -1, 1]),
    (735, [-26, -5, 0, -1]), (785, [-27, -2, -3, -1]), (835, [-28, -3, -2, 1])]

/-- Representations of small integers by escalator 194. -/
def wit194 : List (ℕ × List ℤ) :=
  wit194_0

/-- Escalator 194 represents every positive integer. -/
theorem reps_194 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_194) m :=
  reps_of_certOK (B := basis194) (e := 2) (d := 220) (K := 2) (S := 3) (b := 7)
    (n₀ := 880) (t := 0) (W := wit194) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_194 (hT : TernaryFacts) : ClassOK 194 :=
  fun m hm _ => reps_194 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 195. -/
def basis195 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 195. -/
def wit195 : List (ℕ × List ℤ) :=
  []

/-- Escalator 195 represents every positive integer. -/
theorem reps_195 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_195) m :=
  reps_of_certOK (B := basis195) (e := 2) (d := 9) (K := 1) (S := 2) (b := 4)
    (n₀ := 9) (t := 0) (W := wit195) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_195 (hT : TernaryFacts) : ClassOK 195 :=
  fun m hm _ => reps_195 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 196. -/
def basis196 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 196, part 0. -/
def wit196_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, -1, -1]), (15, [-1, -1, -1, 1]), (35, [-5, -1, -1, -1]), (65, [-7, -2, -1, -1]),
    (85, [-8, 0, -2, -1]), (110, [-10, -1, -1, -1]), (115, [-9, -1, -2, -2]),
    (185, [-13, -2, -1, -1]), (210, [-14, -1, -1, 1]), (235, [-15, -1, -1, -1]),
    (285, [-16, -2, -2, -1]), (310, [-17, 0, -2, -1]), (335, [-17, -1, -3, -1]),
    (385, [-18, -4, -2, 1]), (410, [-20, -1, -1, -1]), (435, [-19, -3, -3, 1])]

/-- Representations of small integers by escalator 196. -/
def wit196 : List (ℕ × List ℤ) :=
  wit196_0

/-- Escalator 196 represents every positive integer. -/
theorem reps_196 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_196) m :=
  reps_of_certOK (B := basis196) (e := 2) (d := 120) (K := 2) (S := 3) (b := 6)
    (n₀ := 480) (t := 0) (W := wit196) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_196 (hT : TernaryFacts) : ClassOK 196 :=
  fun m hm _ => reps_196 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 197. -/
def basis197 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 197, part 0. -/
def wit197_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, 0, -1]), (15, [-2, 0, -1, -1]), (35, [-5, -1, 0, -1]), (65, [-7, -2, 0, -1]),
    (85, [-6, -2, -1, 2]), (110, [-10, -1, 0, -1]), (115, [-10, 0, -1, 1]), (165, [-11, 0, -2, -2]),
    (185, [-13, -2, 0, -1]), (190, [-12, -1, -2, -2]), (210, [-13, -2, -1, -2]),
    (235, [-15, -1, 0, -1]), (285, [-16, -3, -1, -1]), (310, [-15, -1, -1, 3]),
    (335, [-18, 0, -1, -1]), (385, [-19, 0, -2, -1]), (410, [-20, -1, 0, -1]),
    (435, [-20, -1, -1, -2]), (485, [-21, 0, -2, -2]), (510, [-22, -3, 0, -1]),
    (535, [-22, -3, -1, -2]), (610, [-24, -1, -2, 1]), (635, [-25, -1, 0, -1]),
    (685, [-25, 0, -2, 2]), (710, [-26, -1, -2, 1]), (735, [-26, -3, -1, 2])]

/-- Representations of small integers by escalator 197. -/
def wit197 : List (ℕ × List ℤ) :=
  wit197_0

/-- Escalator 197 represents every positive integer. -/
theorem reps_197 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_197) m :=
  reps_of_certOK (B := basis197) (e := 2) (d := 195) (K := 2) (S := 3) (b := 7)
    (n₀ := 780) (t := 0) (W := wit197) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_197 (hT : TernaryFacts) : ClassOK 197 :=
  fun m hm _ => reps_197 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 198. -/
def basis198 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 198. -/
def wit198 : List (ℕ × List ℤ) :=
  []

/-- Escalator 198 represents every positive integer. -/
theorem reps_198 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_198) m :=
  reps_of_certOK (B := basis198) (e := 2) (d := 8) (K := 1) (S := 2) (b := 4)
    (n₀ := 8) (t := 0) (W := wit198) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_198 (hT : TernaryFacts) : ClassOK 198 :=
  fun m hm _ => reps_198 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 199. -/
def basis199 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 2], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 199, part 0. -/
def wit199_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, -1, -1]), (15, [-2, -2, 0, -1]), (35, [-5, -1, -1, -1]), (65, [-6, -2, -1, -2]),
    (85, [-3, -6, 0, -2]), (110, [-10, -1, -1, -1]), (115, [-9, -4, -1, -1]),
    (165, [-11, -4, 0, -2]), (185, [-10, -6, 1, -2]), (190, [-12, -3, -2, -2]),
    (210, [-14, -2, -1, -1]), (215, [-14, -3, 0, -1]), (235, [-15, -1, -1, -1]),
    (265, [-15, -2, -2, -2]), (285, [-16, -2, -1, -2]), (290, [-16, -4, -1, -1]),
    (310, [-16, -5, 1, -1]), (335, [-18, -2, 0, -1]), (365, [-17, -6, 0, -2]),
    (385, [-18, -2, -3, -2]), (390, [-19, -2, -1, -2]), (410, [-20, -1, -1, -1]),
    (415, [-19, -5, 1, -1]), (435, [-20, -3, -2, -1]), (465, [-19, -6, 2, -2]),
    (485, [-21, -4, 0, -2]), (490, [-20, -3, -3, -3]), (510, [-22, -3, 1, -1]),
    (515, [-22, -4, 0, -1]), (535, [-21, -7, -1, -1]), (565, [-21, -8, 0, -2]),
    (590, [-24, -2, -1, -1])]

/-- Representations of small integers by escalator 199, part 1. -/
def wit199_1 : List (ℕ × List ℤ) :=
  [(610, [-24, -4, -1, -1]), (615, [-23, -5, -3, -1]), (665, [-25, -2, -2, -2]),
    (690, [-26, -2, -1, -1]), (715, [-25, -3, -3, -3]), (790, [-27, -2, -3, -2]),
    (815, [-28, -4, 0, -1]), (865, [-27, -8, -2, -2]), (890, [-28, -6, -3, -1]),
    (915, [-29, -6, 1, -1]), (965, [-29, -8, 0, -2]), (1015, [-31, -5, 1, -1]),
    (1065, [-31, -6, 2, -2]), (1090, [-30, -10, -1, -1]), (1115, [-33, -3, 1, -1]),
    (1165, [-33, -6, 0, -2]), (1190, [-34, -4, -1, -1]), (1265, [-35, -2, -2, -2]),
    (1290, [-34, -4, 3, -3]), (1315, [-36, -3, 0, -1]), (1365, [-35, -6, -4, -2]),
    (1390, [-36, -7, -1, -1]), (1415, [-37, -3, -2, -2]), (1465, [-33, -14, -2, -2]),
    (1490, [-38, -3, -2, -2]), (1515, [-38, -5, 2, -1]), (1565, [-39, -4, 0, -2]),
    (1590, [-38, -7, -3, -3]), (1615, [-39, -7, -1, -1]), (1690, [-40, -3, -3, -3]),
    (1715, [-41, -4, -1, -1]), (1765, [-39, -4, -6, -4])]

/-- Representations of small integers by escalator 199, part 2. -/
def wit199_2 : List (ℕ × List ℤ) :=
  [(1790, [-42, -3, 1, -1]), (1815, [-41, -4, 3, -3]), (1865, [-42, -4, 3, -2]),
    (1915, [-42, -9, 0, -1]), (1965, [-44, -2, -1, -2]), (1990, [-44, -5, 1, -1]),
    (2015, [-44, -4, -2, -3]), (2065, [-45, -2, -2, -2]), (2090, [-44, -9, -1, -1]),
    (2165, [-45, -6, -4, -2]), (2190, [-46, -6, 1, -1]), (2215, [-46, -7, -1, -2]),
    (2265, [-47, -4, -2, -2]), (2290, [-42, -16, -3, -1]), (2315, [-48, -2, 0, -1]),
    (2365, [-48, -2, -3, -2]), (2390, [-48, -5, -3, -1]), (2415, [-49, -2, -1, -1]),
    (2465, [-46, -10, 1, -6]), (2490, [-46, -14, -1, -1]), (2515, [-48, -10, -2, -3])]

/-- Representations of small integers by escalator 199. -/
def wit199 : List (ℕ × List ℤ) :=
  wit199_0 ++ wit199_1 ++ wit199_2

/-- Escalator 199 represents every positive integer. -/
theorem reps_199 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_199) m :=
  reps_of_certOK (B := basis199) (e := 2) (d := 630) (K := 2) (S := 3) (b := 7)
    (n₀ := 2520) (t := 0) (W := wit199) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_199 (hT : TernaryFacts) : ClassOK 199 :=
  fun m hm _ => reps_199 hT m hm

theorem classOK_of_lt_09 (hT : TernaryFacts) {j : ℕ} (h₁ : 180 ≤ j) (h₂ : j < 200)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_180 hT
  · exact classOK_181 hT
  · exact classOK_182 hT
  · exact classOK_183 hT
  · exact classOK_184 hT
  · exact classOK_185 hT
  · exact classOK_186 hT
  · exact classOK_187 hT
  · exact classOK_188 hT
  · exact classOK_189 hT
  · exact classOK_190 hT
  · exact classOK_191 hT
  · exact classOK_192 hT
  · exact classOK_193 hT
  · exact classOK_194 hT
  · exact classOK_195 hT
  · exact classOK_196 hT
  · exact classOK_197 hT
  · exact classOK_198 hT
  · exact classOK_199 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
