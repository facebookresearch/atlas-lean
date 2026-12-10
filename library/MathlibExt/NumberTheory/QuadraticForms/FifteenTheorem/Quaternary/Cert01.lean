/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 20 to 39

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 20 to 39, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 20. -/
def basis020 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 20, part 0. -/
def wit020_0 : List (ℕ × List ℤ) :=
  [(14, [-2, 0, -1, -1]), (30, [-4, -2, -1, -1]), (94, [-8, -4, -2, -1])]

/-- Representations of small integers by escalator 20. -/
def wit020 : List (ℕ × List ℤ) :=
  wit020_0

/-- Escalator 20 represents every positive integer. -/
theorem reps_020 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_020) m :=
  reps_of_certOK (B := basis020) (e := 4) (d := 38) (K := 2) (S := 3) (b := 12)
    (n₀ := 152) (t := 0) (W := wit020) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_020 (hT : TernaryFacts) : ClassOK 20 :=
  fun m hm _ => reps_020 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 21. -/
def basis021 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 21. -/
def wit021 : List (ℕ × List ℤ) :=
  []

/-- Escalator 21 represents every positive integer. -/
theorem reps_021 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_021) m :=
  reps_of_certOK (B := basis021) (e := 4) (d := 10) (K := 2) (S := 3) (b := 10)
    (n₀ := 40) (t := 0) (W := wit021) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_021 (hT : TernaryFacts) : ClassOK 21 :=
  fun m hm _ => reps_021 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 22. -/
def basis022 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 22, part 0. -/
def wit022_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, -2, -1])]

/-- Representations of small integers by escalator 22. -/
def wit022 : List (ℕ × List ℤ) :=
  wit022_0

/-- Escalator 22 represents every positive integer. -/
theorem reps_022 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_022) m :=
  reps_of_certOK (B := basis022) (e := 4) (d := 30) (K := 2) (S := 3) (b := 11)
    (n₀ := 120) (t := 0) (W := wit022) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_022 (hT : TernaryFacts) : ClassOK 22 :=
  fun m hm _ => reps_022 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 23. -/
def basis023 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 23, part 0. -/
def wit023_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, -1, -1]), (30, [-3, -3, -1, -1])]

/-- Representations of small integers by escalator 23. -/
def wit023 : List (ℕ × List ℤ) :=
  wit023_0

/-- Escalator 23 represents every positive integer. -/
theorem reps_023 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_023) m :=
  reps_of_certOK (B := basis023) (e := 4) (d := 46) (K := 2) (S := 3) (b := 12)
    (n₀ := 184) (t := 0) (W := wit023) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_023 (hT : TernaryFacts) : ClassOK 23 :=
  fun m hm _ => reps_023 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 24. -/
def basis024 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 24. -/
def wit024 : List (ℕ × List ℤ) :=
  []

/-- Escalator 24 represents every positive integer. -/
theorem reps_024 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_024) m :=
  reps_of_certOK (B := basis024) (e := 4) (d := 12) (K := 1) (S := 2) (b := 8)
    (n₀ := 12) (t := 0) (W := wit024) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_024 (hT : TernaryFacts) : ClassOK 24 :=
  fun m hm _ => reps_024 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 25. -/
def basis025 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 25. -/
def wit025 : List (ℕ × List ℤ) :=
  []

/-- Escalator 25 represents every positive integer. -/
theorem reps_025 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_025) m :=
  reps_of_certOK (B := basis025) (e := 4) (d := 11) (K := 1) (S := 2) (b := 8)
    (n₀ := 11) (t := 0) (W := wit025) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_025 (hT : TernaryFacts) : ClassOK 25 :=
  fun m hm _ => reps_025 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 26. -/
def basis026 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 26, part 0. -/
def wit026_0 : List (ℕ × List ℤ) :=
  [(14, [-1, 0, -1, -1]), (30, [-4, -1, -1, -1]), (46, [-5, -2, -2, -1])]

/-- Representations of small integers by escalator 26. -/
def wit026 : List (ℕ × List ℤ) :=
  wit026_0

/-- Escalator 26 represents every positive integer. -/
theorem reps_026 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_026) m :=
  reps_of_certOK (B := basis026) (e := 6) (d := 50) (K := 1) (S := 2) (b := 10)
    (n₀ := 50) (t := 0) (W := wit026) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_026 (hT : TernaryFacts) : ClassOK 26 :=
  fun m hm _ => reps_026 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 27. -/
def basis027 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 27. -/
def wit027 : List (ℕ × List ℤ) :=
  []

/-- Escalator 27 represents every positive integer. -/
theorem reps_027 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_027) m :=
  reps_of_certOK (B := basis027) (e := 4) (d := 13) (K := 1) (S := 2) (b := 8)
    (n₀ := 13) (t := 0) (W := wit027) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_027 (hT : TernaryFacts) : ClassOK 27 :=
  fun m hm _ => reps_027 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 28. -/
def basis028 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 28, part 0. -/
def wit028_0 : List (ℕ × List ℤ) :=
  [(14, [0, 0, -1, -1]), (30, [-4, 0, -1, -1]), (46, [-4, -4, -1, -1]), (110, [-6, -6, -4, -1]),
    (174, [-12, -4, -1, -1])]

/-- Representations of small integers by escalator 28. -/
def wit028 : List (ℕ × List ℤ) :=
  wit028_0

/-- Escalator 28 represents every positive integer. -/
theorem reps_028 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_028) m :=
  reps_of_certOK (B := basis028) (e := 4) (d := 54) (K := 2) (S := 3) (b := 12)
    (n₀ := 216) (t := 0) (W := wit028) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_028 (hT : TernaryFacts) : ClassOK 28 :=
  fun m hm _ => reps_028 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 29. -/
def basis029 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 29. -/
def wit029 : List (ℕ × List ℤ) :=
  []

/-- Escalator 29 represents every positive integer. -/
theorem reps_029 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_029) m :=
  reps_of_certOK (B := basis029) (e := 4) (d := 14) (K := 2) (S := 3) (b := 10)
    (n₀ := 56) (t := 0) (W := wit029) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_029 (hT : TernaryFacts) : ClassOK 29 :=
  fun m hm _ => reps_029 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 30. -/
def basis030 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 30. -/
def wit030 : List (ℕ × List ℤ) :=
  []

/-- Escalator 30 represents every positive integer. -/
theorem reps_030 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_030) m :=
  reps_of_certOK (B := basis030) (e := 2) (d := 1) (K := 1) (S := 2) (b := 3)
    (n₀ := 1) (t := 0) (W := wit030) hT.reps_1_23 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_030 (hT : TernaryFacts) : ClassOK 30 :=
  fun m hm _ => reps_030 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 31. -/
def basis031 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 31, part 0. -/
def wit031_0 : List (ℕ × List ℤ) :=
  [(6, [-1, -1, -1, -1]), (15, [-2, 0, -2, -1]), (78, [-7, -5, -1, -1])]

/-- Representations of small integers by escalator 31. -/
def wit031 : List (ℕ × List ℤ) :=
  wit031_0

/-- Escalator 31 represents every positive integer. -/
theorem reps_031 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_031) m :=
  reps_of_certOK (B := basis031) (e := 4) (d := 24) (K := 2) (S := 3) (b := 7)
    (n₀ := 96) (t := 0) (W := wit031) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_031 (hT : TernaryFacts) : ClassOK 31 :=
  fun m hm _ => reps_031 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 32. -/
def basis032 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 32, part 0. -/
def wit032_0 : List (ℕ × List ℤ) :=
  [(6, [-1, -1, 0, -1]), (15, [-3, -1, -1, -1]), (87, [-9, -1, -1, -1])]

/-- Representations of small integers by escalator 32. -/
def wit032 : List (ℕ × List ℤ) :=
  wit032_0

/-- Escalator 32 represents every positive integer. -/
theorem reps_032 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_032) m :=
  reps_of_certOK (B := basis032) (e := 4) (d := 33) (K := 2) (S := 3) (b := 7)
    (n₀ := 132) (t := 0) (W := wit032) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_032 (hT : TernaryFacts) : ClassOK 32 :=
  fun m hm _ => reps_032 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 33. -/
def basis033 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 33. -/
def wit033 : List (ℕ × List ℤ) :=
  []

/-- Escalator 33 represents every positive integer. -/
theorem reps_033 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_033) m :=
  reps_of_certOK (B := basis033) (e := 2) (d := 4) (K := 1) (S := 2) (b := 4)
    (n₀ := 4) (t := 0) (W := wit033) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_033 (hT : TernaryFacts) : ClassOK 33 :=
  fun m hm _ => reps_033 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 34. -/
def basis034 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 34, part 0. -/
def wit034_0 : List (ℕ × List ℤ) :=
  [(6, [-1, 0, 0, -1]), (15, [-3, -1, 0, -1]), (33, [-4, -2, -2, -1])]

/-- Representations of small integers by escalator 34. -/
def wit034 : List (ℕ × List ℤ) :=
  wit034_0

/-- Escalator 34 represents every positive integer. -/
theorem reps_034 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_034) m :=
  reps_of_certOK (B := basis034) (e := 4) (d := 42) (K := 2) (S := 3) (b := 7)
    (n₀ := 168) (t := 0) (W := wit034) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_034 (hT : TernaryFacts) : ClassOK 34 :=
  fun m hm _ => reps_034 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 35. -/
def basis035 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 35. -/
def wit035 : List (ℕ × List ℤ) :=
  []

/-- Escalator 35 represents every positive integer. -/
theorem reps_035 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_035) m :=
  reps_of_certOK (B := basis035) (e := 2) (d := 5) (K := 1) (S := 2) (b := 4)
    (n₀ := 5) (t := 0) (W := wit035) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_035 (hT : TernaryFacts) : ClassOK 35 :=
  fun m hm _ => reps_035 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 36. -/
def basis036 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 36. -/
def wit036 : List (ℕ × List ℤ) :=
  []

/-- Escalator 36 represents every positive integer. -/
theorem reps_036 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_036) m :=
  reps_of_certOK (B := basis036) (e := 2) (d := 3) (K := 1) (S := 2) (b := 4)
    (n₀ := 3) (t := 0) (W := wit036) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_036 (hT : TernaryFacts) : ClassOK 36 :=
  fun m hm _ => reps_036 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 37. -/
def basis037 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 37, part 0. -/
def wit037_0 : List (ℕ × List ℤ) :=
  [(6, [0, 0, 0, -1]), (15, [-3, 0, 0, -1]), (33, [-5, -1, -1, -1]), (42, [-6, 0, 0, -1]),
    (105, [-9, -1, -1, -2]), (186, [-12, -6, 0, -1])]

/-- Representations of small integers by escalator 37. -/
def wit037 : List (ℕ × List ℤ) :=
  wit037_0

/-- Escalator 37 represents every positive integer. -/
theorem reps_037 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_037) m :=
  reps_of_certOK (B := basis037) (e := 4) (d := 51) (K := 2) (S := 3) (b := 7)
    (n₀ := 204) (t := 0) (W := wit037) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_037 (hT : TernaryFacts) : ClassOK 37 :=
  fun m hm _ => reps_037 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 38. -/
def basis038 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 38. -/
def wit038 : List (ℕ × List ℤ) :=
  []

/-- Escalator 38 represents every positive integer. -/
theorem reps_038 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_038) m :=
  reps_of_certOK (B := basis038) (e := 4) (d := 6) (K := 2) (S := 3) (b := 5)
    (n₀ := 24) (t := 0) (W := wit038) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_038 (hT : TernaryFacts) : ClassOK 38 :=
  fun m hm _ => reps_038 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 39. -/
def basis039 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, -3], [0, 0, -1, 2]]

/-- Representations of small integers by escalator 39, part 0. -/
def wit039_0 : List (ℕ × List ℤ) :=
  [(5, [-1, -1, -1, 0]), (30, [-2, -4, -1, -2]), (70, [-6, -4, -3, -2]), (95, [-8, -4, -2, -3]),
    (145, [-11, -3, -3, -2])]

/-- Representations of small integers by escalator 39. -/
def wit039 : List (ℕ × List ℤ) :=
  wit039_0

/-- Escalator 39 represents every positive integer. -/
theorem reps_039 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_039) m :=
  reps_of_certOK (B := basis039) (e := 2) (d := 40) (K := 2) (S := 3) (b := 6)
    (n₀ := 160) (t := 0) (W := wit039) hT.reps_1_23 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_039 (hT : TernaryFacts) : ClassOK 39 :=
  fun m hm _ => reps_039 hT m hm

theorem classOK_of_lt_01 (hT : TernaryFacts) {j : ℕ} (h₁ : 20 ≤ j) (h₂ : j < 40)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_020 hT
  · exact classOK_021 hT
  · exact classOK_022 hT
  · exact classOK_023 hT
  · exact classOK_024 hT
  · exact classOK_025 hT
  · exact classOK_026 hT
  · exact classOK_027 hT
  · exact classOK_028 hT
  · exact classOK_029 hT
  · exact classOK_030 hT
  · exact classOK_031 hT
  · exact classOK_032 hT
  · exact classOK_033 hT
  · exact classOK_034 hT
  · exact classOK_035 hT
  · exact classOK_036 hT
  · exact classOK_037 hT
  · exact classOK_038 hT
  · exact classOK_039 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
