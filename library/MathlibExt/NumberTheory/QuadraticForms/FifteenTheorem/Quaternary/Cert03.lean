/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 60 to 79

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 60 to 79, checked by `decide +kernel`.
The escalators 65, 66, 71, 72, 74, 75 of `hard4` are left out.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 60. -/
def basis060 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 0], [0, 0, -1, -1], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 60. -/
def wit060 : List (ℕ × List ℤ) :=
  []

/-- Escalator 60 represents every positive integer. -/
theorem reps_060 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_060) m :=
  reps_of_certOK (B := basis060) (e := 4) (d := 10) (K := 2) (S := 3) (b := 10)
    (n₀ := 40) (t := 0) (W := wit060) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_060 (hT : TernaryFacts) : ClassOK 60 :=
  fun m hm _ => reps_060 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 61. -/
def basis061 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -2], [0, 0, 0, -4], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 61, part 0. -/
def wit061_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -2, -1, -1]), (30, [-4, -2, -1, 1]), (46, [-6, -2, -1, -1])]

/-- Representations of small integers by escalator 61. -/
def wit061 : List (ℕ × List ℤ) :=
  wit061_0

/-- Escalator 61 represents every positive integer. -/
theorem reps_061 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_061) m :=
  reps_of_certOK (B := basis061) (e := 4) (d := 52) (K := 1) (S := 2) (b := 10)
    (n₀ := 52) (t := 0) (W := wit061) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_061 (hT : TernaryFacts) : ClassOK 61 :=
  fun m hm _ => reps_061 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 62. -/
def basis062 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -1], [0, 0, 0, -2], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 62. -/
def wit062 : List (ℕ × List ℤ) :=
  []

/-- Escalator 62 represents every positive integer. -/
theorem reps_062 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_062) m :=
  reps_of_certOK (B := basis062) (e := 4) (d := 14) (K := 2) (S := 3) (b := 10)
    (n₀ := 56) (t := 0) (W := wit062) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_062 (hT : TernaryFacts) : ClassOK 62 :=
  fun m hm _ => reps_062 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 63. -/
def basis063 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, -1], [0, 0, -1, -4], [0, 0, -1, 2]]

/-- Representations of small integers by escalator 63, part 0. -/
def wit063_0 : List (ℕ × List ℤ) :=
  [(5, [-1, -1, -1, 0]), (13, [-3, -1, -1, 0]), (21, [-3, 0, -1, 1]), (29, [-5, -1, -1, 0]),
    (37, [-5, 0, -1, 1]), (53, [-7, -1, -1, 0]), (61, [-7, 0, -1, 1]), (69, [-7, -2, -1, -2]),
    (77, [-7, -4, -1, 0]), (85, [-9, -1, -1, 0]), (93, [-9, 0, -1, 1]), (101, [-9, -2, -1, -2])]

/-- Representations of small integers by escalator 63. -/
def wit063 : List (ℕ × List ℤ) :=
  wit063_0

/-- Escalator 63 represents every positive integer. -/
theorem reps_063 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_063) m :=
  reps_of_certOK (B := basis063) (e := 4) (d := 102) (K := 1) (S := 2) (b := 11)
    (n₀ := 102) (t := 0) (W := wit063) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_063 (hT : TernaryFacts) : ClassOK 63 :=
  fun m hm _ => reps_063 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 64. -/
def basis064 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -6], [0, 0, 0, -11], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 64, part 0. -/
def wit064_0 : List (ℕ × List ℤ) :=
  [(5, [-1, -1, -1, 0]), (13, [-3, -1, -1, 0]), (21, [-3, -1, -1, 1]), (29, [-5, -1, -1, 0]),
    (37, [-5, -1, -1, 1]), (53, [-7, -1, -1, 0]), (61, [-7, -1, -1, 1]), (69, [-5, -5, -1, 0]),
    (77, [-7, -4, -1, 0]), (85, [-9, -1, -1, 0]), (93, [-9, -1, -1, 1]), (101, [-7, -5, -3, -1]),
    (109, [-9, -4, -1, 0]), (133, [-11, -1, -1, 1]), (141, [-9, -5, -3, -2]),
    (149, [-11, -4, -1, 0]), (157, [-11, -4, -1, -2]), (165, [-11, -5, -1, 0]),
    (173, [-13, -1, -1, 0]), (181, [-13, -1, -1, 1]), (197, [-13, -4, -1, 0]),
    (205, [-13, -4, -1, -2]), (213, [-13, -5, -1, 0]), (221, [-13, -5, -3, -1]),
    (229, [-15, -1, -1, 0]), (237, [-15, -1, -1, 1]), (245, [-11, -7, -5, -2]),
    (253, [-15, -4, -1, 0]), (269, [-15, -5, -1, 0]), (277, [-15, -5, -3, -1]),
    (285, [-15, -5, -3, -2]), (293, [-17, -1, -1, 0])]

/-- Representations of small integers by escalator 64, part 1. -/
def wit064_1 : List (ℕ × List ℤ) :=
  [(301, [-17, -1, -1, 1]), (309, [-15, -7, -3, -1]), (317, [-17, -4, -1, 0]),
    (341, [-17, -5, -3, -1]), (349, [-17, -5, -3, -2]), (357, [-17, -5, -1, -3]),
    (365, [-19, -1, -1, 0]), (373, [-19, -1, -1, 1]), (381, [-17, -7, -3, 0]),
    (389, [-19, -4, -1, 0]), (397, [-19, -4, -1, -2]), (413, [-19, -5, -3, -1])]

/-- Representations of small integers by escalator 64. -/
def wit064 : List (ℕ × List ℤ) :=
  wit064_0 ++ wit064_1

/-- Escalator 64 represents every positive integer. -/
theorem reps_064 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_064) m :=
  reps_of_certOK (B := basis064) (e := 4) (d := 418) (K := 1) (S := 2) (b := 13)
    (n₀ := 418) (t := 0) (W := wit064) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_064 (hT : TernaryFacts) : ClassOK 64 :=
  fun m hm _ => reps_064 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 67. -/
def basis067 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -1], [0, 0, 0, -2], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 67, part 0. -/
def wit067_0 : List (ℕ × List ℤ) :=
  [(5, [-1, -1, -1, 0]), (13, [-3, -1, -1, 0])]

/-- Representations of small integers by escalator 67. -/
def wit067 : List (ℕ × List ℤ) :=
  wit067_0

/-- Escalator 67 represents every positive integer. -/
theorem reps_067 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_067) m :=
  reps_of_certOK (B := basis067) (e := 4) (d := 14) (K := 1) (S := 2) (b := 8)
    (n₀ := 14) (t := 0) (W := wit067) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_067 (hT : TernaryFacts) : ClassOK 67 :=
  fun m hm _ => reps_067 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 68. -/
def basis068 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -2], [0, 0, 0, -3], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 68, part 0. -/
def wit068_0 : List (ℕ × List ℤ) :=
  [(7, [0, -2, -1, -1]), (15, [-2, 0, -1, 1]), (23, [-4, -2, -1, -1]), (55, [-6, -2, -1, 1]),
    (87, [-8, -4, -1, -1])]

/-- Representations of small integers by escalator 68. -/
def wit068 : List (ℕ × List ℤ) :=
  wit068_0

/-- Escalator 68 represents every positive integer. -/
theorem reps_068 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_068) m :=
  reps_of_certOK (B := basis068) (e := 4) (d := 27) (K := 2) (S := 3) (b := 11)
    (n₀ := 108) (t := 0) (W := wit068) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_068 (hT : TernaryFacts) : ClassOK 68 :=
  fun m hm _ => reps_068 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 69. -/
def basis069 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -5], [0, 0, 0, -10], [0, 0, -1, -2]]

/-- Representations of small integers by escalator 69, part 0. -/
def wit069_0 : List (ℕ × List ℤ) :=
  [(15, [-2, -2, -1, -1]), (35, [-4, -3, -1, -1]), (40, [-6, -1, -1, 0]), (65, [-7, -3, -1, 0]),
    (85, [-9, -1, -1, 0]), (90, [-8, -1, -2, -2]), (110, [-8, -5, -2, 0]), (115, [-10, -2, -1, 1]),
    (165, [-11, -5, -1, 0]), (185, [-13, -3, -1, 0]), (190, [-12, -5, -2, 0]),
    (210, [-14, -1, -2, 0]), (215, [-14, -3, -1, -1]), (235, [-12, -7, -3, -1]),
    (250, [-15, -2, -2, 1]), (265, [-15, -3, -1, 2]), (285, [-15, -5, -1, -2]),
    (290, [-16, -3, -2, -2]), (310, [-15, -6, -4, -1]), (365, [-19, -1, -1, 0]),
    (390, [-17, -6, -4, 1]), (415, [-20, -2, -1, 1]), (465, [-21, -2, -1, -2]),
    (490, [-21, -2, -2, -3]), (515, [-22, -4, -1, -1]), (565, [-23, -3, -3, 0]),
    (590, [-24, -1, -2, 0]), (615, [-23, -7, -2, 0]), (665, [-25, -3, -1, 2]),
    (690, [-26, -1, -2, 0]), (715, [-24, -7, -1, 3]), (790, [-27, -4, -4, -1])]

/-- Representations of small integers by escalator 69, part 1. -/
def wit069_1 : List (ℕ × List ℤ) :=
  [(815, [-28, -4, -1, -1]), (865, [-29, -2, -1, -2]), (890, [-29, -2, -2, -3]),
    (915, [-30, -2, -1, 1]), (965, [-31, -1, -1, 0]), (1015, [-30, -8, -3, -1]),
    (1065, [-32, -4, -2, 1]), (1090, [-30, -9, -4, 2]), (1115, [-33, -1, -2, -2]),
    (1165, [-33, -6, -2, -2]), (1190, [-34, -3, -2, -2]), (1265, [-35, -3, -1, 2]),
    (1290, [-35, -6, -2, -1]), (1315, [-36, -3, -1, -1])]

/-- Representations of small integers by escalator 69. -/
def wit069 : List (ℕ × List ℤ) :=
  wit069_0 ++ wit069_1

/-- Escalator 69 represents every positive integer except 10. -/
theorem reps_069 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) (ht : m ≠ 10) :
    Represents (ofList 4 escalator4_069) m :=
  reps_of_certOK (B := basis069) (e := 2) (d := 330) (K := 2) (S := 3) (b := 7)
    (n₀ := 1320) (t := 10) (W := wit069) hT.reps_125 (by decide +kernel) m hm
    ht

theorem classOK_069 (hT : TernaryFacts) : ClassOK 69 :=
  fun m hm h => reps_069 hT m hm (h (69, 10) (by decide) rfl)

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 70. -/
def basis070 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -1], [0, 0, 0, -2], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 70, part 0. -/
def wit070_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, -1, -1])]

/-- Representations of small integers by escalator 70. -/
def wit070 : List (ℕ × List ℤ) :=
  wit070_0

/-- Escalator 70 represents every positive integer. -/
theorem reps_070 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_070) m :=
  reps_of_certOK (B := basis070) (e := 2) (d := 14) (K := 1) (S := 2) (b := 4)
    (n₀ := 14) (t := 0) (W := wit070) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_070 (hT : TernaryFacts) : ClassOK 70 :=
  fun m hm _ => reps_070 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 73. -/
def basis073 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -5], [0, 0, 0, -9], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 73, part 0. -/
def wit073_0 : List (ℕ × List ℤ) :=
  [(7, [0, -1, -1, -1]), (15, [-2, -1, -1, 1]), (23, [-4, -1, -1, -1]), (31, [-4, -3, -1, -1]),
    (39, [-5, -1, -2, 0]), (47, [-6, -1, -1, 1]), (55, [-5, -3, -2, -2]), (71, [-8, -1, -1, -1]),
    (79, [-8, -3, -1, -1]), (87, [-7, -1, -2, 2]), (95, [-9, -1, -2, 0]), (103, [-9, -3, -2, 0]),
    (111, [-10, -1, -1, 1]), (119, [-9, -1, -2, 2]), (127, [-10, -3, -1, 1]),
    (143, [-11, -3, -2, 0]), (151, [-12, -1, -1, -1]), (159, [-12, -3, -1, -1]),
    (167, [-11, -5, -2, -2]), (183, [-13, -1, -2, 0]), (191, [-13, -3, -2, 0]),
    (199, [-13, -3, -2, -2]), (215, [-13, -5, -2, -2]), (223, [-14, -3, -1, 1]),
    (231, [-14, -3, -3, -1]), (239, [-15, -1, -2, 0]), (247, [-15, -3, -2, 0]),
    (255, [-15, -3, -2, -2]), (263, [-16, -1, -1, -1]), (271, [-16, -3, -1, -1]),
    (391, [-19, -3, -2, -2]), (519, [-22, -3, -3, -1])]

/-- Representations of small integers by escalator 73, part 1. -/
def wit073_1 : List (ℕ × List ℤ) :=
  [(647, [-25, -3, -2, 0]), (727, [-26, -5, -3, -1]), (903, [-28, -7, -5, -1]),
    (1031, [-32, -1, -1, -1])]

/-- Representations of small integers by escalator 73. -/
def wit073 : List (ℕ × List ℤ) :=
  wit073_0 ++ wit073_1

/-- Escalator 73 represents every positive integer. -/
theorem reps_073 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_073) m :=
  reps_of_certOK (B := basis073) (e := 4) (d := 279) (K := 2) (S := 3) (b := 15)
    (n₀ := 1116) (t := 0) (W := wit073) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_073 (hT : TernaryFacts) : ClassOK 73 :=
  fun m hm _ => reps_073 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 76. -/
def basis076 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, -1], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 76. -/
def wit076 : List (ℕ × List ℤ) :=
  []

/-- Escalator 76 represents every positive integer. -/
theorem reps_076 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_076) m :=
  reps_of_certOK (B := basis076) (e := 4) (d := 8) (K := 1) (S := 2) (b := 8)
    (n₀ := 8) (t := 0) (W := wit076) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_076 (hT : TernaryFacts) : ClassOK 76 :=
  fun m hm _ => reps_076 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 77. -/
def basis077 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 77, part 0. -/
def wit077_0 : List (ℕ × List ℤ) :=
  [(10, [-2, -1, 0, -1]), (26, [-3, -2, -1, 1])]

/-- Representations of small integers by escalator 77. -/
def wit077 : List (ℕ × List ℤ) :=
  wit077_0

/-- Escalator 77 represents every positive integer. -/
theorem reps_077 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_077) m :=
  reps_of_certOK (B := basis077) (e := 4) (d := 33) (K := 1) (S := 2) (b := 10)
    (n₀ := 33) (t := 0) (W := wit077) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_077 (hT : TernaryFacts) : ClassOK 77 :=
  fun m hm _ => reps_077 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 78. -/
def basis078 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 78. -/
def wit078 : List (ℕ × List ℤ) :=
  []

/-- Escalator 78 represents every positive integer. -/
theorem reps_078 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_078) m :=
  reps_of_certOK (B := basis078) (e := 4) (d := 3) (K := 1) (S := 2) (b := 6)
    (n₀ := 3) (t := 0) (W := wit078) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_078 (hT : TernaryFacts) : ClassOK 78 :=
  fun m hm _ => reps_078 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 79. -/
def basis079 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -1], [0, 0, -1, -2], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 79, part 0. -/
def wit079_0 : List (ℕ × List ℤ) :=
  [(7, [-2, -1, -1, 0]), (15, [-3, -1, 0, -1])]

/-- Representations of small integers by escalator 79. -/
def wit079 : List (ℕ × List ℤ) :=
  wit079_0

/-- Escalator 79 represents every positive integer. -/
theorem reps_079 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_079) m :=
  reps_of_certOK (B := basis079) (e := 4) (d := 18) (K := 1) (S := 2) (b := 9)
    (n₀ := 18) (t := 0) (W := wit079) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_079 (hT : TernaryFacts) : ClassOK 79 :=
  fun m hm _ => reps_079 hT m hm

theorem classOK_of_lt_03 (hT : TernaryFacts) {j : ℕ} (h₁ : 60 ≤ j) (h₂ : j < 80)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_060 hT
  · exact classOK_061 hT
  · exact classOK_062 hT
  · exact classOK_063 hT
  · exact classOK_064 hT
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact classOK_067 hT
  · exact classOK_068 hT
  · exact classOK_069 hT
  · exact classOK_070 hT
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact classOK_073 hT
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact classOK_076 hT
  · exact classOK_077 hT
  · exact classOK_078 hT
  · exact classOK_079 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
