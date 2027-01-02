/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 0 to 19

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 0 to 19, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 0. -/
def basis000 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 0. -/
def wit000 : List (ℕ × List ℤ) :=
  []

/-- Escalator 0 represents every positive integer. -/
theorem reps_000 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_000) m :=
  reps_of_certOK (B := basis000) (e := 4) (d := 1) (K := 1) (S := 2) (b := 5)
    (n₀ := 1) (t := 0) (W := wit000) hT.reps_111 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_000 (hT : TernaryFacts) : ClassOK 0 :=
  fun m hm _ => reps_000 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 1. -/
def basis001 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 1. -/
def wit001 : List (ℕ × List ℤ) :=
  []

/-- Escalator 1 represents every positive integer. -/
theorem reps_001 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_001) m :=
  reps_of_certOK (B := basis001) (e := 4) (d := 1) (K := 1) (S := 2) (b := 5)
    (n₀ := 1) (t := 0) (W := wit001) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_001 (hT : TernaryFacts) : ClassOK 1 :=
  fun m hm _ => reps_001 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 2. -/
def basis002 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 2. -/
def wit002 : List (ℕ × List ℤ) :=
  []

/-- Escalator 2 represents every positive integer. -/
theorem reps_002 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_002) m :=
  reps_of_certOK (B := basis002) (e := 2) (d := 1) (K := 1) (S := 2) (b := 3)
    (n₀ := 1) (t := 0) (W := wit002) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_002 (hT : TernaryFacts) : ClassOK 2 :=
  fun m hm _ => reps_002 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 3. -/
def basis003 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 3. -/
def wit003 : List (ℕ × List ℤ) :=
  []

/-- Escalator 3 represents every positive integer. -/
theorem reps_003 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_003) m :=
  reps_of_certOK (B := basis003) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit003) hT.reps_111 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_003 (hT : TernaryFacts) : ClassOK 3 :=
  fun m hm _ => reps_003 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 4. -/
def basis004 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 4. -/
def wit004 : List (ℕ × List ℤ) :=
  []

/-- Escalator 4 represents every positive integer. -/
theorem reps_004 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_004) m :=
  reps_of_certOK (B := basis004) (e := 4) (d := 5) (K := 1) (S := 2) (b := 7)
    (n₀ := 5) (t := 0) (W := wit004) hT.reps_111 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_004 (hT : TernaryFacts) : ClassOK 4 :=
  fun m hm _ => reps_004 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 5. -/
def basis005 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, -1, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 5. -/
def wit005 : List (ℕ × List ℤ) :=
  []

/-- Escalator 5 represents every positive integer. -/
theorem reps_005 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_005) m :=
  reps_of_certOK (B := basis005) (e := 4) (d := 2) (K := 1) (S := 2) (b := 6)
    (n₀ := 2) (t := 0) (W := wit005) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_005 (hT : TernaryFacts) : ClassOK 5 :=
  fun m hm _ => reps_005 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 6. -/
def basis006 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 6. -/
def wit006 : List (ℕ × List ℤ) :=
  []

/-- Escalator 6 represents every positive integer. -/
theorem reps_006 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_006) m :=
  reps_of_certOK (B := basis006) (e := 4) (d := 7) (K := 2) (S := 3) (b := 9)
    (n₀ := 28) (t := 0) (W := wit006) hT.reps_111 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_006 (hT : TernaryFacts) : ClassOK 6 :=
  fun m hm _ => reps_006 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 7. -/
def basis007 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 7. -/
def wit007 : List (ℕ × List ℤ) :=
  []

/-- Escalator 7 represents every positive integer. -/
theorem reps_007 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_007) m :=
  reps_of_certOK (B := basis007) (e := 4) (d := 1) (K := 1) (S := 2) (b := 5)
    (n₀ := 1) (t := 0) (W := wit007) hT.reps_122 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_007 (hT : TernaryFacts) : ClassOK 7 :=
  fun m hm _ => reps_007 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 8. -/
def basis008 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 8. -/
def wit008 : List (ℕ × List ℤ) :=
  []

/-- Escalator 8 represents every positive integer. -/
theorem reps_008 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_008) m :=
  reps_of_certOK (B := basis008) (e := 4) (d := 14) (K := 2) (S := 3) (b := 10)
    (n₀ := 56) (t := 0) (W := wit008) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_008 (hT : TernaryFacts) : ClassOK 8 :=
  fun m hm _ => reps_008 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 9. -/
def basis009 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 9. -/
def wit009 : List (ℕ × List ℤ) :=
  []

/-- Escalator 9 represents every positive integer. -/
theorem reps_009 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_009) m :=
  reps_of_certOK (B := basis009) (e := 4) (d := 1) (K := 1) (S := 2) (b := 5)
    (n₀ := 1) (t := 0) (W := wit009) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_009 (hT : TernaryFacts) : ClassOK 9 :=
  fun m hm _ => reps_009 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 10. -/
def basis010 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 10. -/
def wit010 : List (ℕ × List ℤ) :=
  []

/-- Escalator 10 represents every positive integer. -/
theorem reps_010 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_010) m :=
  reps_of_certOK (B := basis010) (e := 2) (d := 2) (K := 1) (S := 2) (b := 3)
    (n₀ := 2) (t := 0) (W := wit010) hT.reps_113 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_010 (hT : TernaryFacts) : ClassOK 10 :=
  fun m hm _ => reps_010 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 11. -/
def basis011 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 11. -/
def wit011 : List (ℕ × List ℤ) :=
  []

/-- Escalator 11 represents every positive integer. -/
theorem reps_011 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_011) m :=
  reps_of_certOK (B := basis011) (e := 4) (d := 1) (K := 1) (S := 2) (b := 5)
    (n₀ := 1) (t := 0) (W := wit011) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_011 (hT : TernaryFacts) : ClassOK 11 :=
  fun m hm _ => reps_011 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 12. -/
def basis012 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 12. -/
def wit012 : List (ℕ × List ℤ) :=
  []

/-- Escalator 12 represents every positive integer. -/
theorem reps_012 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_012) m :=
  reps_of_certOK (B := basis012) (e := 4) (d := 5) (K := 1) (S := 2) (b := 7)
    (n₀ := 5) (t := 0) (W := wit012) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_012 (hT : TernaryFacts) : ClassOK 12 :=
  fun m hm _ => reps_012 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 13. -/
def basis013 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, -1], [0, -1, -1, 0], [0, -1, 1, 0]]

/-- Representations of small integers by escalator 13. -/
def wit013 : List (ℕ × List ℤ) :=
  []

/-- Escalator 13 represents every positive integer. -/
theorem reps_013 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_013) m :=
  reps_of_certOK (B := basis013) (e := 4) (d := 1) (K := 2) (S := 3) (b := 7)
    (n₀ := 4) (t := 0) (W := wit013) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_013 (hT : TernaryFacts) : ClassOK 13 :=
  fun m hm _ => reps_013 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 14. -/
def basis014 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 14. -/
def wit014 : List (ℕ × List ℤ) :=
  []

/-- Escalator 14 represents every positive integer. -/
theorem reps_014 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_014) m :=
  reps_of_certOK (B := basis014) (e := 4) (d := 1) (K := 2) (S := 3) (b := 7)
    (n₀ := 4) (t := 0) (W := wit014) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_014 (hT : TernaryFacts) : ClassOK 14 :=
  fun m hm _ => reps_014 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 15. -/
def basis015 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 15. -/
def wit015 : List (ℕ × List ℤ) :=
  []

/-- Escalator 15 represents every positive integer. -/
theorem reps_015 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_015) m :=
  reps_of_certOK (B := basis015) (e := 4) (d := 1) (K := 2) (S := 3) (b := 7)
    (n₀ := 4) (t := 0) (W := wit015) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_015 (hT : TernaryFacts) : ClassOK 15 :=
  fun m hm _ => reps_015 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 16. -/
def basis016 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 16. -/
def wit016 : List (ℕ × List ℤ) :=
  []

/-- Escalator 16 represents every positive integer. -/
theorem reps_016 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_016) m :=
  reps_of_certOK (B := basis016) (e := 4) (d := 7) (K := 1) (S := 2) (b := 7)
    (n₀ := 7) (t := 0) (W := wit016) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_016 (hT : TernaryFacts) : ClassOK 16 :=
  fun m hm _ => reps_016 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 17. -/
def basis017 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 17, part 0. -/
def wit017_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, -1, -1]), (30, [-4, -1, -2, -1])]

/-- Representations of small integers by escalator 17. -/
def wit017 : List (ℕ × List ℤ) :=
  wit017_0

/-- Escalator 17 represents every positive integer. -/
theorem reps_017 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_017) m :=
  reps_of_certOK (B := basis017) (e := 6) (d := 34) (K := 1) (S := 2) (b := 10)
    (n₀ := 34) (t := 0) (W := wit017) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_017 (hT : TernaryFacts) : ClassOK 17 :=
  fun m hm _ => reps_017 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 18. -/
def basis018 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 18. -/
def wit018 : List (ℕ × List ℤ) :=
  []

/-- Escalator 18 represents every positive integer. -/
theorem reps_018 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_018) m :=
  reps_of_certOK (B := basis018) (e := 4) (d := 9) (K := 1) (S := 2) (b := 8)
    (n₀ := 9) (t := 0) (W := wit018) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_018 (hT : TernaryFacts) : ClassOK 18 :=
  fun m hm _ => reps_018 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 19. -/
def basis019 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 19. -/
def wit019 : List (ℕ × List ℤ) :=
  []

/-- Escalator 19 represents every positive integer. -/
theorem reps_019 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_019) m :=
  reps_of_certOK (B := basis019) (e := 4) (d := 8) (K := 1) (S := 2) (b := 8)
    (n₀ := 8) (t := 0) (W := wit019) hT.reps_112 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_019 (hT : TernaryFacts) : ClassOK 19 :=
  fun m hm _ => reps_019 hT m hm

theorem classOK_of_lt_00 (hT : TernaryFacts) {j : ℕ} (h₁ : 0 ≤ j) (h₂ : j < 20)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_000 hT
  · exact classOK_001 hT
  · exact classOK_002 hT
  · exact classOK_003 hT
  · exact classOK_004 hT
  · exact classOK_005 hT
  · exact classOK_006 hT
  · exact classOK_007 hT
  · exact classOK_008 hT
  · exact classOK_009 hT
  · exact classOK_010 hT
  · exact classOK_011 hT
  · exact classOK_012 hT
  · exact classOK_013 hT
  · exact classOK_014 hT
  · exact classOK_015 hT
  · exact classOK_016 hT
  · exact classOK_017 hT
  · exact classOK_018 hT
  · exact classOK_019 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
