/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 200 to 206

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 200 to 206, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 200. -/
def basis200 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 4], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 200, part 0. -/
def wit200_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, 0, -1]), (15, [-2, -1, -1, -1]), (35, [-5, -1, 0, -1]), (65, [-5, -2, 0, -2]),
    (85, [-5, -4, -2, -2]), (110, [-10, -1, 0, -1]), (115, [-10, -2, -1, -1]),
    (165, [-11, -2, -2, -2]), (185, [-10, -6, -1, -2]), (190, [-12, -4, -2, -1]),
    (210, [-14, -2, 0, -1]), (215, [-14, -1, 1, -1]), (235, [-15, -1, 0, -1]),
    (265, [-15, -2, 0, -2]), (285, [-15, -4, -2, -2]), (290, [-16, -4, 0, -1]),
    (310, [-15, -6, -1, -2]), (335, [-18, -1, -1, -1]), (365, [-17, -2, 2, -2]),
    (385, [-18, -2, -3, -2]), (390, [-17, -6, 1, -2]), (410, [-20, -1, 0, -1]),
    (415, [-20, -2, -1, -1]), (435, [-20, -4, -1, -1]), (465, [-19, -4, -4, -2]),
    (485, [-21, -2, -2, -2]), (490, [-20, -3, 0, -3]), (510, [-22, -2, -2, -1]),
    (515, [-22, -3, 1, -1]), (535, [-22, -5, -1, -1]), (565, [-21, -6, 2, -2]),
    (590, [-24, -2, 0, -1])]

/-- Representations of small integers by escalator 200, part 1. -/
def wit200_1 : List (ℕ × List ℤ) :=
  [(610, [-24, -4, 0, -1]), (615, [-23, -3, -4, -1]), (635, [-25, -1, 0, -1]),
    (665, [-25, -2, 0, -2]), (685, [-25, -4, -2, -2]), (690, [-26, -2, 0, -1]),
    (710, [-26, -4, 0, -1]), (715, [-25, -3, 0, -3]), (735, [-26, -5, 1, -1]),
    (785, [-27, -4, 0, -2]), (790, [-27, -2, -3, -2]), (815, [-28, -3, 1, -1]),
    (835, [-28, -5, -1, -1]), (865, [-27, -8, 0, -2]), (885, [-29, -2, -2, -2]),
    (910, [-30, -1, 0, -1]), (935, [-30, -4, -1, -1]), (985, [-30, -6, -1, -2]),
    (1010, [-30, -7, 0, -2]), (1085, [-32, -2, -3, -2]), (1110, [-32, -3, -4, -1]),
    (1135, [-33, -4, -2, -1]), (1185, [-31, -8, 0, -4]), (1210, [-32, -8, -4, -1]),
    (1235, [-35, -1, 0, -1]), (1285, [-35, -4, -2, -2]), (1310, [-36, -2, 0, -1]),
    (1335, [-35, -7, 0, -2]), (1385, [-35, -4, 0, -4]), (1410, [-36, -7, -2, -2]),
    (1435, [-36, -7, -1, -3]), (1510, [-37, -4, -5, -2])]

/-- Representations of small integers by escalator 200, part 2. -/
def wit200_2 : List (ℕ × List ℤ) :=
  [(1535, [-39, -2, 0, -1]), (1585, [-38, -4, -5, -2]), (1610, [-40, -1, 0, -1]),
    (1635, [-40, -4, -1, -1]), (1685, [-40, -6, -1, -2]), (1735, [-40, -6, -3, -3]),
    (1785, [-41, -4, -4, -2]), (1810, [-42, -4, -2, -1]), (1835, [-42, -6, -1, -1]),
    (1885, [-41, -10, -2, -2]), (1910, [-43, -2, -3, -2]), (1985, [-43, -8, 0, -2]),
    (2010, [-44, -5, -2, -2]), (2035, [-45, -1, 0, -1]), (2085, [-45, -4, -2, -2]),
    (2110, [-45, -6, -1, -2]), (2135, [-46, -1, 1, -1]), (2185, [-46, -4, 1, -2]),
    (2210, [-46, -7, 0, -1]), (2235, [-47, -2, -2, -1]), (2285, [-47, -2, 2, -2]),
    (2310, [-47, -6, 1, -2]), (2335, [-48, -3, 1, -1]), (2410, [-48, -7, -2, -1]),
    (2435, [-49, -4, 0, -1]), (2485, [-48, -6, -3, -4]), (2510, [-50, -1, 0, -1]),
    (2535, [-50, -4, -1, -1]), (2585, [-50, -6, -1, -2]), (2635, [-51, -4, 0, -1]),
    (2685, [-49, -12, -2, -2]), (2710, [-51, -6, -3, -2])]

/-- Representations of small integers by escalator 200, part 3. -/
def wit200_3 : List (ℕ × List ℤ) :=
  [(2735, [-52, -3, 1, -1]), (2785, [-51, -8, -4, -2]), (2810, [-52, -7, -2, -1]),
    (2885, [-53, -2, 2, -2]), (2910, [-53, -6, 1, -2]), (2935, [-54, -1, 1, -1]),
    (2985, [-54, -4, 1, -2]), (3010, [-54, -7, 0, -1]), (3035, [-55, -1, 0, -1]),
    (3085, [-55, -4, -2, -2]), (3110, [-55, -6, -1, -2]), (3135, [-55, -7, 0, -2]),
    (3185, [-55, -4, 0, -4]), (3210, [-56, -5, -2, -2]), (3235, [-56, -3, -3, -3]),
    (3310, [-57, -2, -3, -2]), (3335, [-57, -3, -4, -1]), (3385, [-57, -8, 0, -2]),
    (3410, [-58, -4, -2, -1]), (3435, [-58, -6, -1, -1])]

/-- Representations of small integers by escalator 200. -/
def wit200 : List (ℕ × List ℤ) :=
  wit200_0 ++ wit200_1 ++ wit200_2 ++ wit200_3

/-- Escalator 200 represents every positive integer. -/
theorem reps_200 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_200) m :=
  reps_of_certOK (B := basis200) (e := 2) (d := 870) (K := 2) (S := 3) (b := 8)
    (n₀ := 3480) (t := 0) (W := wit200) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_200 (hT : TernaryFacts) : ClassOK 200 :=
  fun m hm _ => reps_200 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 201. -/
def basis201 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 5], [0, 0, -1, 2], [0, 0, 0, 10]]

/-- Representations of small integers by escalator 201, part 0. -/
def wit201_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, 0, -1]), (15, [-1, -2, 0, -1]), (35, [-5, -1, 0, -1]), (65, [-6, -3, 1, -1]),
    (85, [-8, -2, 1, -1]), (110, [-10, -1, 0, -1]), (115, [-9, -4, 0, -1]), (165, [-12, -2, 1, -1]),
    (185, [-12, -4, 1, -1]), (190, [-13, -2, 1, -1]), (210, [-14, -2, 0, -1]),
    (215, [-13, -3, 0, -2]), (235, [-15, -1, 0, -1]), (265, [-15, -2, 0, -2]),
    (285, [-16, -3, 1, -1]), (290, [-16, -4, 0, -1]), (310, [-17, -2, 1, -1]),
    (335, [-17, -3, 0, -2]), (365, [-18, -4, 1, -1]), (385, [-18, -3, -3, -1]),
    (390, [-19, -3, 1, -1]), (410, [-20, -1, 0, -1]), (415, [-17, -6, 0, -3]),
    (435, [-19, -5, 2, -1]), (465, [-20, -4, 1, -2]), (485, [-20, -4, 3, -1]),
    (490, [-21, -2, 1, -2]), (510, [-22, -1, -2, -1]), (515, [-21, -5, 2, -1]),
    (535, [-21, -7, 0, -1]), (565, [-20, -5, -5, -1]), (590, [-24, -2, 0, -1])]

/-- Representations of small integers by escalator 201, part 1. -/
def wit201_1 : List (ℕ × List ℤ) :=
  [(610, [-24, -4, 0, -1]), (615, [-24, -1, -1, -2]), (635, [-25, -1, 0, -1]),
    (665, [-25, -2, 0, -2]), (685, [-24, -6, -3, -1]), (690, [-26, -2, 0, -1]),
    (710, [-26, -4, 0, -1]), (715, [-26, -1, -1, -2]), (735, [-25, -7, -2, -1]),
    (785, [-27, -4, 0, -2]), (790, [-27, -3, -3, -1]), (815, [-27, -6, -2, -1]),
    (835, [-27, -4, -4, -1]), (865, [-27, -8, 0, -2]), (885, [-28, -7, 1, -1]),
    (890, [-29, -2, 1, -2]), (910, [-30, -1, 0, -1]), (915, [-29, -5, 2, -1]),
    (965, [-30, -4, 1, -2]), (1015, [-29, -7, -4, -2]), (1065, [-32, -4, 1, -1]),
    (1090, [-32, -5, -2, -1]), (1115, [-33, -1, -2, -1]), (1165, [-30, -11, -1, -3]),
    (1190, [-34, -4, 0, -1]), (1265, [-35, -2, 0, -2]), (1290, [-35, -4, 1, -2]),
    (1315, [-35, -3, 0, -3]), (1365, [-34, -10, 1, -2]), (1390, [-37, -2, 1, -1]),
    (1415, [-37, -3, 0, -2]), (1465, [-38, -2, 1, -1])]

/-- Representations of small integers by escalator 201, part 2. -/
def wit201_2 : List (ℕ × List ℤ) :=
  [(1490, [-38, -3, 0, -2]), (1515, [-38, -5, -1, -2]), (1565, [-38, -6, -3, -2]),
    (1590, [-38, -8, 2, -1]), (1615, [-39, -7, 0, -1]), (1690, [-40, -3, 0, -3]),
    (1715, [-41, -4, 0, -1]), (1765, [-41, -4, 2, -2]), (1790, [-42, -1, -2, -1]),
    (1815, [-41, -6, -2, -3]), (1865, [-42, -7, 1, -1]), (1915, [-43, -5, -2, -1]),
    (1965, [-44, -3, 1, -1]), (1990, [-42, -9, -4, -1]), (2015, [-44, -5, 1, -2]),
    (2065, [-45, -2, 0, -2]), (2090, [-45, -4, 1, -2]), (2165, [-46, -2, 1, -2]),
    (2190, [-46, -5, 2, -1]), (2215, [-45, -10, 0, -1]), (2265, [-47, -4, 0, -2]),
    (2290, [-46, -7, -4, -2]), (2315, [-47, -4, -4, -1]), (2365, [-48, -3, -3, -1]),
    (2390, [-48, -6, -2, -1]), (2415, [-49, -2, 0, -1]), (2465, [-48, -9, 1, -1]),
    (2490, [-49, -6, -1, -2]), (2515, [-47, -12, 0, -3]), (2590, [-50, -3, 0, -3]),
    (2615, [-51, -2, 0, -1]), (2665, [-50, -5, -5, -1])]

/-- Representations of small integers by escalator 201, part 3. -/
def wit201_3 : List (ℕ × List ℤ) :=
  [(2690, [-51, -6, -1, -2]), (2715, [-50, -7, -5, -2]), (2765, [-52, -3, -3, -1]),
    (2815, [-52, -7, -1, -2]), (2865, [-53, -4, 0, -2]), (2890, [-51, -12, 1, -2]),
    (2915, [-53, -4, -4, -1]), (2965, [-54, -2, 1, -2]), (2990, [-54, -5, 2, -1]),
    (3065, [-55, -2, 0, -2]), (3090, [-55, -4, 1, -2]), (3115, [-55, -3, 0, -3]),
    (3165, [-56, -3, 1, -1]), (3190, [-55, -5, -5, -1]), (3215, [-56, -5, 1, -2]),
    (3265, [-56, -8, 1, -1]), (3290, [-57, -4, 1, -1]), (3315, [-57, -5, -2, -1]),
    (3365, [-57, -6, 2, -2]), (3390, [-58, -1, -2, -1]), (3415, [-57, -9, 0, -2]),
    (3490, [-58, -6, 0, -3]), (3515, [-59, -4, 0, -1]), (3565, [-59, -4, 2, -2]),
    (3590, [-59, -6, -3, -1]), (3615, [-59, -6, -2, -3]), (3665, [-60, -4, 1, -2]),
    (3715, [-59, -3, -6, -3])]

/-- Representations of small integers by escalator 201. -/
def wit201 : List (ℕ × List ℤ) :=
  wit201_0 ++ wit201_1 ++ wit201_2 ++ wit201_3

/-- Escalator 201 represents every positive integer. -/
theorem reps_201 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_201) m :=
  reps_of_certOK (B := basis201) (e := 2) (d := 930) (K := 2) (S := 3) (b := 8)
    (n₀ := 3720) (t := 0) (W := wit201) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_201 (hT : TernaryFacts) : ClassOK 201 :=
  fun m hm _ => reps_201 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 202. -/
def basis202 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 202, part 0. -/
def wit202_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, 0, -1]), (15, [-1, -2, 0, -1]), (35, [-5, -1, 0, -1])]

/-- Representations of small integers by escalator 202. -/
def wit202 : List (ℕ × List ℤ) :=
  wit202_0

/-- Escalator 202 represents every positive integer. -/
theorem reps_202 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_202) m :=
  reps_of_certOK (B := basis202) (e := 2) (d := 38) (K := 1) (S := 2) (b := 5)
    (n₀ := 38) (t := 0) (W := wit202) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_202 (hT : TernaryFacts) : ClassOK 202 :=
  fun m hm _ => reps_202 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 203. -/
def basis203 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 203, part 0. -/
def wit203_0 : List (ℕ × List ℤ) :=
  [(375, [-15, -5, -4, -2])]

/-- Representations of small integers by escalator 203. -/
def wit203 : List (ℕ × List ℤ) :=
  wit203_0

/-- Escalator 203 represents every positive integer except 15. -/
theorem reps_203 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) (ht : m ≠ 15) :
    Represents (ofList 4 escalator4_203) m :=
  reps_of_certOK (B := basis203) (e := 2) (d := 5) (K := 2) (S := 3) (b := 4)
    (n₀ := 20) (t := 15) (W := wit203) hT.reps_125 (by decide +kernel) m hm
    ht

theorem classOK_203 (hT : TernaryFacts) : ClassOK 203 :=
  fun m hm h => reps_203 hT m hm (h (203, 15) (by decide) rfl)

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 204. -/
def basis204 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 2], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 204, part 0. -/
def wit204_0 : List (ℕ × List ℤ) :=
  [(10, [0, 0, 0, -1]), (15, [-2, 0, -1, -1]), (35, [-5, 0, 0, -1]), (65, [-6, -3, -1, -1]),
    (85, [-8, -1, -1, 1]), (110, [-10, 0, 0, -1]), (115, [-8, -4, -1, 1]), (165, [-12, -1, -1, 1]),
    (185, [-10, -4, -1, 2]), (190, [-13, -1, -1, 1]), (210, [-10, -6, -2, 1]),
    (215, [-14, -2, -1, -1]), (265, [-15, -3, -2, -1]), (290, [-14, -6, -2, -1]),
    (365, [-17, -4, -2, -2]), (390, [-19, -3, -1, -1]), (415, [-19, -4, -2, -1]),
    (465, [-21, -1, -2, -1]), (490, [-20, -5, 0, -2]), (515, [-21, 0, -4, -1]),
    (565, [-21, -5, -4, -1]), (590, [-23, -5, -1, -1]), (615, [-24, -1, -1, -2]),
    (665, [-25, -3, -2, -1]), (690, [-24, -2, -4, 1]), (715, [-26, -1, -1, -2]),
    (790, [-27, -5, -1, -1]), (815, [-27, 0, -2, -3]), (865, [-29, -1, -2, -1]),
    (890, [-28, -4, -4, -1]), (915, [-29, 0, -4, -1])]

/-- Representations of small integers by escalator 204. -/
def wit204 : List (ℕ × List ℤ) :=
  wit204_0

/-- Escalator 204 represents every positive integer. -/
theorem reps_204 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_204) m :=
  reps_of_certOK (B := basis204) (e := 2) (d := 230) (K := 2) (S := 3) (b := 7)
    (n₀ := 920) (t := 0) (W := wit204) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_204 (hT : TernaryFacts) : ClassOK 204 :=
  fun m hm _ => reps_204 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 205. -/
def basis205 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 205, part 0. -/
def wit205_0 : List (ℕ × List ℤ) :=
  [(10, [0, 0, 0, -1]), (15, [0, -1, -1, -1]), (35, [-5, 0, 0, -1]), (65, [-5, 0, 0, -2]),
    (85, [-8, -2, -1, -1]), (110, [-10, 0, 0, -1]), (115, [-10, -1, -1, -1]),
    (165, [-12, -2, -1, -1]), (185, [-12, 0, -1, -2]), (190, [-13, -2, -1, -1]),
    (210, [-13, 0, -1, -2]), (215, [-14, -1, -1, 1]), (235, [-15, 0, 0, -1]),
    (285, [-15, -5, 0, -1]), (310, [-17, -2, -1, -1]), (335, [-16, -3, -3, 1]),
    (385, [-18, 0, -3, 1]), (410, [-20, 0, 0, -1]), (435, [-20, -3, -1, 1]),
    (485, [-21, -3, -2, -1]), (510, [-22, 0, -2, -1]), (535, [-22, -1, -3, -1]),
    (610, [-24, -2, -2, -1]), (635, [-25, 0, 0, -1]), (685, [-25, -5, 0, -1]),
    (710, [-26, -2, -2, -1]), (735, [-26, -3, -1, -2]), (785, [-26, -2, -1, 3]),
    (835, [-28, -1, -3, -1]), (885, [-29, -3, -2, -1]), (910, [-30, 0, 0, -1]),
    (935, [-30, -3, -1, 1])]

/-- Representations of small integers by escalator 205. -/
def wit205 : List (ℕ × List ℤ) :=
  wit205_0

/-- Escalator 205 represents every positive integer. -/
theorem reps_205 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_205) m :=
  reps_of_certOK (B := basis205) (e := 2) (d := 245) (K := 2) (S := 3) (b := 7)
    (n₀ := 980) (t := 0) (W := wit205) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_205 (hT : TernaryFacts) : ClassOK 205 :=
  fun m hm _ => reps_205 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 206. -/
def basis206 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 206. -/
def wit206 : List (ℕ × List ℤ) :=
  []

/-- Escalator 206 represents every positive integer. -/
theorem reps_206 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_206) m :=
  reps_of_certOK (B := basis206) (e := 2) (d := 10) (K := 2) (S := 3) (b := 5)
    (n₀ := 40) (t := 0) (W := wit206) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_206 (hT : TernaryFacts) : ClassOK 206 :=
  fun m hm _ => reps_206 hT m hm

theorem classOK_of_lt_10 (hT : TernaryFacts) {j : ℕ} (h₁ : 200 ≤ j) (h₂ : j < 207)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_200 hT
  · exact classOK_201 hT
  · exact classOK_202 hT
  · exact classOK_203 hT
  · exact classOK_204 hT
  · exact classOK_205 hT
  · exact classOK_206 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
