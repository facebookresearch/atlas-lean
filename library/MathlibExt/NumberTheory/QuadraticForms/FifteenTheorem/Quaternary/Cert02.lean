/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 40 to 59

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 40 to 59, checked by `decide +kernel`.
The escalators 52 of `hard4` are left out.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 40. -/
def basis040 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 40. -/
def wit040 : List (ℕ × List ℤ) :=
  []

/-- Escalator 40 represents every positive integer. -/
theorem reps_040 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_040) m :=
  reps_of_certOK (B := basis040) (e := 2) (d := 2) (K := 1) (S := 2) (b := 3)
    (n₀ := 2) (t := 0) (W := wit040) hT.reps_1_23 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_040 (hT : TernaryFacts) : ClassOK 40 :=
  fun m hm _ => reps_040 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 41. -/
def basis041 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 41. -/
def wit041 : List (ℕ × List ℤ) :=
  []

/-- Escalator 41 represents every positive integer. -/
theorem reps_041 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_041) m :=
  reps_of_certOK (B := basis041) (e := 4) (d := 2) (K := 2) (S := 3) (b := 8)
    (n₀ := 8) (t := 0) (W := wit041) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_041 (hT : TernaryFacts) : ClassOK 41 :=
  fun m hm _ => reps_041 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 42. -/
def basis042 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 0], [0, -1, 0, 1], [0, -1, 0, -1]]

/-- Representations of small integers by escalator 42. -/
def wit042 : List (ℕ × List ℤ) :=
  []

/-- Escalator 42 represents every positive integer. -/
theorem reps_042 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_042) m :=
  reps_of_certOK (B := basis042) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit042) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_042 (hT : TernaryFacts) : ClassOK 42 :=
  fun m hm _ => reps_042 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 43. -/
def basis043 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 0], [0, -1, 1, 0], [0, 0, 0, -1]]

/-- Representations of small integers by escalator 43. -/
def wit043 : List (ℕ × List ℤ) :=
  []

/-- Escalator 43 represents every positive integer. -/
theorem reps_043 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_043) m :=
  reps_of_certOK (B := basis043) (e := 4) (d := 2) (K := 1) (S := 2) (b := 6)
    (n₀ := 2) (t := 0) (W := wit043) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_043 (hT : TernaryFacts) : ClassOK 43 :=
  fun m hm _ => reps_043 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 44. -/
def basis044 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 44. -/
def wit044 : List (ℕ × List ℤ) :=
  []

/-- Escalator 44 represents every positive integer. -/
theorem reps_044 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_044) m :=
  reps_of_certOK (B := basis044) (e := 4) (d := 2) (K := 1) (S := 2) (b := 6)
    (n₀ := 2) (t := 0) (W := wit044) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_044 (hT : TernaryFacts) : ClassOK 44 :=
  fun m hm _ => reps_044 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 45. -/
def basis045 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 45, part 0. -/
def wit045_0 : List (ℕ × List ℤ) :=
  [(7, [-1, -1, -1, -1])]

/-- Representations of small integers by escalator 45. -/
def wit045 : List (ℕ × List ℤ) :=
  wit045_0

/-- Escalator 45 represents every positive integer. -/
theorem reps_045 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_045) m :=
  reps_of_certOK (B := basis045) (e := 4) (d := 14) (K := 1) (S := 2) (b := 8)
    (n₀ := 14) (t := 0) (W := wit045) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_045 (hT : TernaryFacts) : ClassOK 45 :=
  fun m hm _ => reps_045 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 46. -/
def basis046 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 46. -/
def wit046 : List (ℕ × List ℤ) :=
  []

/-- Escalator 46 represents every positive integer. -/
theorem reps_046 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_046) m :=
  reps_of_certOK (B := basis046) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit046) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_046 (hT : TernaryFacts) : ClassOK 46 :=
  fun m hm _ => reps_046 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 47. -/
def basis047 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 47, part 0. -/
def wit047_0 : List (ℕ × List ℤ) :=
  [(7, [-1, -1, -1, -1]), (15, [-3, -1, -1, -1])]

/-- Representations of small integers by escalator 47. -/
def wit047 : List (ℕ × List ℤ) :=
  wit047_0

/-- Escalator 47 represents every positive integer. -/
theorem reps_047 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_047) m :=
  reps_of_certOK (B := basis047) (e := 4) (d := 20) (K := 1) (S := 2) (b := 9)
    (n₀ := 20) (t := 0) (W := wit047) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_047 (hT : TernaryFacts) : ClassOK 47 :=
  fun m hm _ => reps_047 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 48. -/
def basis048 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 48. -/
def wit048 : List (ℕ × List ℤ) :=
  []

/-- Escalator 48 represents every positive integer. -/
theorem reps_048 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_048) m :=
  reps_of_certOK (B := basis048) (e := 4) (d := 2) (K := 1) (S := 2) (b := 6)
    (n₀ := 2) (t := 0) (W := wit048) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_048 (hT : TernaryFacts) : ClassOK 48 :=
  fun m hm _ => reps_048 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 49. -/
def basis049 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 49. -/
def wit049 : List (ℕ × List ℤ) :=
  []

/-- Escalator 49 represents every positive integer. -/
theorem reps_049 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_049) m :=
  reps_of_certOK (B := basis049) (e := 4) (d := 2) (K := 1) (S := 2) (b := 6)
    (n₀ := 2) (t := 0) (W := wit049) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_049 (hT : TernaryFacts) : ClassOK 49 :=
  fun m hm _ => reps_049 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 50. -/
def basis050 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 50. -/
def wit050 : List (ℕ × List ℤ) :=
  []

/-- Escalator 50 represents every positive integer. -/
theorem reps_050 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_050) m :=
  reps_of_certOK (B := basis050) (e := 4) (d := 2) (K := 1) (S := 2) (b := 6)
    (n₀ := 2) (t := 0) (W := wit050) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_050 (hT : TernaryFacts) : ClassOK 50 :=
  fun m hm _ => reps_050 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 51. -/
def basis051 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 51. -/
def wit051 : List (ℕ × List ℤ) :=
  []

/-- Escalator 51 represents every positive integer. -/
theorem reps_051 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_051) m :=
  reps_of_certOK (B := basis051) (e := 4) (d := 5) (K := 1) (S := 2) (b := 7)
    (n₀ := 5) (t := 0) (W := wit051) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_051 (hT : TernaryFacts) : ClassOK 51 :=
  fun m hm _ => reps_051 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 53. -/
def basis053 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 53, part 0. -/
def wit053_0 : List (ℕ × List ℤ) :=
  [(7, [0, -1, 0, -1]), (15, [-2, -2, 0, -1]), (23, [-4, -1, 0, -1])]

/-- Representations of small integers by escalator 53. -/
def wit053 : List (ℕ × List ℤ) :=
  wit053_0

/-- Escalator 53 represents every positive integer. -/
theorem reps_053 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_053) m :=
  reps_of_certOK (B := basis053) (e := 4) (d := 26) (K := 1) (S := 2) (b := 9)
    (n₀ := 26) (t := 0) (W := wit053) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_053 (hT : TernaryFacts) : ClassOK 53 :=
  fun m hm _ => reps_053 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 54. -/
def basis054 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 54. -/
def wit054 : List (ℕ × List ℤ) :=
  []

/-- Escalator 54 represents every positive integer. -/
theorem reps_054 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_054) m :=
  reps_of_certOK (B := basis054) (e := 4) (d := 7) (K := 2) (S := 3) (b := 9)
    (n₀ := 28) (t := 0) (W := wit054) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_054 (hT : TernaryFacts) : ClassOK 54 :=
  fun m hm _ => reps_054 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 55. -/
def basis055 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, -3], [0, 0, 0, -6], [0, 0, -1, -2]]

/-- Representations of small integers by escalator 55, part 0. -/
def wit055_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, -2, -1]), (26, [-4, -1, -2, 0]), (42, [-5, -3, -2, -1]), (58, [-7, -1, -2, -1]),
    (74, [-8, -1, -2, 0])]

/-- Representations of small integers by escalator 55. -/
def wit055 : List (ℕ × List ℤ) :=
  wit055_0

/-- Escalator 55 represents every positive integer. -/
theorem reps_055 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_055) m :=
  reps_of_certOK (B := basis055) (e := 6) (d := 78) (K := 1) (S := 2) (b := 11)
    (n₀ := 78) (t := 0) (W := wit055) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_055 (hT : TernaryFacts) : ClassOK 55 :=
  fun m hm _ => reps_055 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 56. -/
def basis056 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 1], [0, 0, 0, 5]]

/-- Representations of small integers by escalator 56, part 0. -/
def wit056_0 : List (ℕ × List ℤ) :=
  [(5, [-1, -1, 0, -1]), (30, [-5, -1, -1, -1]), (55, [-6, -3, -1, -2]), (70, [-5, -3, -3, -3]),
    (105, [-10, -1, -1, -1]), (130, [-11, -1, -1, 1]), (155, [-10, -6, -3, -2]),
    (205, [-14, -1, -1, 1]), (230, [-15, -1, -1, -1]), (255, [-15, -1, -2, 2]),
    (305, [-17, -3, -2, -1]), (330, [-17, -5, -3, -1])]

/-- Representations of small integers by escalator 56. -/
def wit056 : List (ℕ × List ℤ) :=
  wit056_0

/-- Escalator 56 represents every positive integer. -/
theorem reps_056 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_056) m :=
  reps_of_certOK (B := basis056) (e := 2) (d := 85) (K := 2) (S := 3) (b := 6)
    (n₀ := 340) (t := 0) (W := wit056) hT.reps_1_23 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_056 (hT : TernaryFacts) : ClassOK 56 :=
  fun m hm _ => reps_056 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 57. -/
def basis057 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 2], [0, 0, 0, 6]]

/-- Representations of small integers by escalator 57, part 0. -/
def wit057_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -2, -1, -1]), (26, [-3, -3, -1, -1]), (42, [-5, -3, -1, -1]), (58, [-7, -2, -1, -1]),
    (74, [-7, -1, -3, -1]), (106, [-9, -1, -3, -1]), (154, [-11, -4, 1, -1]),
    (218, [-14, -3, 0, -2]), (282, [-16, -3, -2, -2]), (346, [-18, -3, 0, -2]),
    (410, [-19, -5, 1, -1])]

/-- Representations of small integers by escalator 57. -/
def wit057 : List (ℕ × List ℤ) :=
  wit057_0

/-- Escalator 57 represents every positive integer. -/
theorem reps_057 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_057) m :=
  reps_of_certOK (B := basis057) (e := 4) (d := 114) (K := 2) (S := 3) (b := 13)
    (n₀ := 456) (t := 0) (W := wit057) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_057 (hT : TernaryFacts) : ClassOK 57 :=
  fun m hm _ => reps_057 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 58. -/
def basis058 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 58, part 0. -/
def wit058_0 : List (ℕ × List ℤ) :=
  [(40, [-6, -1, 0, -1])]

/-- Representations of small integers by escalator 58. -/
def wit058 : List (ℕ × List ℤ) :=
  wit058_0

/-- Escalator 58 represents every positive integer except 10. -/
theorem reps_058 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) (ht : m ≠ 10) :
    Represents (ofList 4 escalator4_058) m :=
  reps_of_certOK (B := basis058) (e := 6) (d := 14) (K := 1) (S := 2) (b := 8)
    (n₀ := 14) (t := 10) (W := wit058) hT.reps_123 (by decide +kernel) m hm
    ht

theorem classOK_058 (hT : TernaryFacts) : ClassOK 58 :=
  fun m hm h => reps_058 hT m hm (h (58, 10) (by decide) rfl)

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 59. -/
def basis059 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 1], [0, -1, 0, -2], [0, 0, -1, -1]]

/-- Representations of small integers by escalator 59, part 0. -/
def wit059_0 : List (ℕ × List ℤ) :=
  [(14, [0, -3, -2, 0])]

/-- Representations of small integers by escalator 59. -/
def wit059 : List (ℕ × List ℤ) :=
  wit059_0

/-- Escalator 59 represents every positive integer. -/
theorem reps_059 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_059) m :=
  reps_of_certOK (B := basis059) (e := 4) (d := 20) (K := 1) (S := 2) (b := 9)
    (n₀ := 20) (t := 0) (W := wit059) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_059 (hT : TernaryFacts) : ClassOK 59 :=
  fun m hm _ => reps_059 hT m hm

theorem classOK_of_lt_02 (hT : TernaryFacts) {j : ℕ} (h₁ : 40 ≤ j) (h₂ : j < 60)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_040 hT
  · exact classOK_041 hT
  · exact classOK_042 hT
  · exact classOK_043 hT
  · exact classOK_044 hT
  · exact classOK_045 hT
  · exact classOK_046 hT
  · exact classOK_047 hT
  · exact classOK_048 hT
  · exact classOK_049 hT
  · exact classOK_050 hT
  · exact classOK_051 hT
  · exact absurd (by decide) hj
  · exact classOK_053 hT
  · exact classOK_054 hT
  · exact classOK_055 hT
  · exact classOK_056 hT
  · exact classOK_057 hT
  · exact classOK_058 hT
  · exact classOK_059 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
