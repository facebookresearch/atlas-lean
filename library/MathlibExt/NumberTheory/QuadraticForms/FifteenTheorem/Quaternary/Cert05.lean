/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 100 to 119

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 100 to 119, checked by `decide +kernel`.
The escalators 119 of `hard4` are left out.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 100. -/
def basis100 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 100. -/
def wit100 : List (ℕ × List ℤ) :=
  []

/-- Escalator 100 represents every positive integer. -/
theorem reps_100 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_100) m :=
  reps_of_certOK (B := basis100) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit100) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_100 (hT : TernaryFacts) : ClassOK 100 :=
  fun m hm _ => reps_100 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 101. -/
def basis101 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 101, part 0. -/
def wit101_0 : List (ℕ × List ℤ) :=
  [(14, [-2, 0, -1, -1]), (30, [-2, -2, -2, -1])]

/-- Representations of small integers by escalator 101. -/
def wit101 : List (ℕ × List ℤ) :=
  wit101_0

/-- Escalator 101 represents every positive integer. -/
theorem reps_101 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_101) m :=
  reps_of_certOK (B := basis101) (e := 4) (d := 36) (K := 1) (S := 2) (b := 10)
    (n₀ := 36) (t := 0) (W := wit101) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_101 (hT : TernaryFacts) : ClassOK 101 :=
  fun m hm _ => reps_101 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 102. -/
def basis102 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 102, part 0. -/
def wit102_0 : List (ℕ × List ℤ) :=
  [(14, [-2, 0, 0, -1]), (30, [-4, -1, -1, -1]), (46, [-6, 0, 0, -1]), (62, [-2, -3, -3, -1]),
    (78, [-8, -1, -1, -1]), (94, [-8, -3, -1, -1]), (110, [-10, 0, 0, -1]), (142, [-10, -4, 0, -1])]

/-- Representations of small integers by escalator 102. -/
def wit102 : List (ℕ × List ℤ) :=
  wit102_0

/-- Escalator 102 represents every positive integer. -/
theorem reps_102 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_102) m :=
  reps_of_certOK (B := basis102) (e := 4) (d := 156) (K := 1) (S := 2) (b := 12)
    (n₀ := 156) (t := 0) (W := wit102) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_102 (hT : TernaryFacts) : ClassOK 102 :=
  fun m hm _ => reps_102 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 103. -/
def basis103 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 103. -/
def wit103 : List (ℕ × List ℤ) :=
  []

/-- Escalator 103 represents every positive integer. -/
theorem reps_103 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_103) m :=
  reps_of_certOK (B := basis103) (e := 4) (d := 10) (K := 2) (S := 3) (b := 10)
    (n₀ := 40) (t := 0) (W := wit103) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_103 (hT : TernaryFacts) : ClassOK 103 :=
  fun m hm _ => reps_103 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 104. -/
def basis104 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 104, part 0. -/
def wit104_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -2, -1, -1]), (30, [-3, -3, -1, -1]), (46, [-5, -3, -1, -1]), (62, [-7, -2, -1, -1]),
    (78, [-6, -3, -2, -2]), (94, [-9, -2, -1, -1])]

/-- Representations of small integers by escalator 104. -/
def wit104 : List (ℕ × List ℤ) :=
  wit104_0

/-- Escalator 104 represents every positive integer. -/
theorem reps_104 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_104) m :=
  reps_of_certOK (B := basis104) (e := 4) (d := 100) (K := 1) (S := 2) (b := 11)
    (n₀ := 100) (t := 0) (W := wit104) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_104 (hT : TernaryFacts) : ClassOK 104 :=
  fun m hm _ => reps_104 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 105. -/
def basis105 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 105, part 0. -/
def wit105_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -2, -1, -1])]

/-- Representations of small integers by escalator 105. -/
def wit105 : List (ℕ × List ℤ) :=
  wit105_0

/-- Escalator 105 represents every positive integer. -/
theorem reps_105 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_105) m :=
  reps_of_certOK (B := basis105) (e := 4) (d := 30) (K := 2) (S := 3) (b := 11)
    (n₀ := 120) (t := 0) (W := wit105) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_105 (hT : TernaryFacts) : ClassOK 105 :=
  fun m hm _ => reps_105 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 106. -/
def basis106 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 106, part 0. -/
def wit106_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -2, 0, -1]), (30, [-3, -3, 0, -1]), (46, [-5, -3, 0, -1]), (62, [-7, -2, 0, -1]),
    (78, [-7, -1, 2, -1]), (94, [-9, -2, 0, -1]), (110, [-9, -1, 2, -1])]

/-- Representations of small integers by escalator 106. -/
def wit106 : List (ℕ × List ℤ) :=
  wit106_0

/-- Escalator 106 represents every positive integer. -/
theorem reps_106 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_106) m :=
  reps_of_certOK (B := basis106) (e := 4) (d := 132) (K := 1) (S := 2) (b := 12)
    (n₀ := 132) (t := 0) (W := wit106) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_106 (hT : TernaryFacts) : ClassOK 106 :=
  fun m hm _ => reps_106 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 107. -/
def basis107 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 107, part 0. -/
def wit107_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -2, 0, -1]), (30, [-3, -3, 0, -1])]

/-- Representations of small integers by escalator 107. -/
def wit107 : List (ℕ × List ℤ) :=
  wit107_0

/-- Escalator 107 represents every positive integer. -/
theorem reps_107 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_107) m :=
  reps_of_certOK (B := basis107) (e := 6) (d := 34) (K := 1) (S := 2) (b := 10)
    (n₀ := 34) (t := 0) (W := wit107) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_107 (hT : TernaryFacts) : ClassOK 107 :=
  fun m hm _ => reps_107 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 108. -/
def basis108 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 108. -/
def wit108 : List (ℕ × List ℤ) :=
  []

/-- Escalator 108 represents every positive integer. -/
theorem reps_108 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_108) m :=
  reps_of_certOK (B := basis108) (e := 4) (d := 7) (K := 1) (S := 2) (b := 7)
    (n₀ := 7) (t := 0) (W := wit108) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_108 (hT : TernaryFacts) : ClassOK 108 :=
  fun m hm _ => reps_108 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 109. -/
def basis109 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 109, part 0. -/
def wit109_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, -1, -1]), (30, [-3, 0, -2, -1]), (46, [-5, 0, -2, -1]), (62, [-7, -1, -1, -1]),
    (78, [-7, -3, -1, -1]), (94, [-9, -1, -1, -1]), (110, [-9, -3, -1, -1])]

/-- Representations of small integers by escalator 109. -/
def wit109 : List (ℕ × List ℤ) :=
  wit109_0

/-- Escalator 109 represents every positive integer. -/
theorem reps_109 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_109) m :=
  reps_of_certOK (B := basis109) (e := 4) (d := 140) (K := 1) (S := 2) (b := 12)
    (n₀ := 140) (t := 0) (W := wit109) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_109 (hT : TernaryFacts) : ClassOK 109 :=
  fun m hm _ => reps_109 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 110. -/
def basis110 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 110, part 0. -/
def wit110_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, -1, -1]), (30, [-3, -1, -2, -1])]

/-- Representations of small integers by escalator 110. -/
def wit110 : List (ℕ × List ℤ) :=
  wit110_0

/-- Escalator 110 represents every positive integer. -/
theorem reps_110 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_110) m :=
  reps_of_certOK (B := basis110) (e := 4) (d := 40) (K := 1) (S := 2) (b := 10)
    (n₀ := 40) (t := 0) (W := wit110) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_110 (hT : TernaryFacts) : ClassOK 110 :=
  fun m hm _ => reps_110 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 111. -/
def basis111 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 111, part 0. -/
def wit111_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, 0, -1]), (30, [-3, -2, -1, -1]), (46, [-5, -2, -1, -1]), (62, [-7, -1, 0, -1]),
    (78, [-7, -3, 0, -1]), (94, [-9, -1, 0, -1]), (110, [-9, -3, 0, -1]), (142, [-11, -2, -1, -1]),
    (158, [-8, -5, -1, -2])]

/-- Representations of small integers by escalator 111. -/
def wit111 : List (ℕ × List ℤ) :=
  wit111_0

/-- Escalator 111 represents every positive integer. -/
theorem reps_111 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_111) m :=
  reps_of_certOK (B := basis111) (e := 4) (d := 172) (K := 1) (S := 2) (b := 12)
    (n₀ := 172) (t := 0) (W := wit111) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_111 (hT : TernaryFacts) : ClassOK 111 :=
  fun m hm _ => reps_111 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 112. -/
def basis112 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 112. -/
def wit112 : List (ℕ × List ℤ) :=
  []

/-- Escalator 112 represents every positive integer. -/
theorem reps_112 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_112) m :=
  reps_of_certOK (B := basis112) (e := 4) (d := 11) (K := 1) (S := 2) (b := 8)
    (n₀ := 11) (t := 0) (W := wit112) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_112 (hT : TernaryFacts) : ClassOK 112 :=
  fun m hm _ => reps_112 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 113. -/
def basis113 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 113, part 0. -/
def wit113_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, -1, -1]), (30, [-3, -2, 1, -1]), (46, [-5, -2, 1, -1]), (62, [-7, -1, -1, -1]),
    (78, [-7, -3, 1, -1]), (94, [-9, -1, -1, -1]), (110, [-9, -3, 1, -1]), (142, [-11, -2, 1, -1]),
    (158, [-11, -4, -1, -1])]

/-- Representations of small integers by escalator 113. -/
def wit113 : List (ℕ × List ℤ) :=
  wit113_0

/-- Escalator 113 represents every positive integer. -/
theorem reps_113 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_113) m :=
  reps_of_certOK (B := basis113) (e := 4) (d := 164) (K := 1) (S := 2) (b := 12)
    (n₀ := 164) (t := 0) (W := wit113) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_113 (hT : TernaryFacts) : ClassOK 113 :=
  fun m hm _ => reps_113 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 114. -/
def basis114 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 114, part 0. -/
def wit114_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, -1, -1]), (30, [-3, -1, -2, -1])]

/-- Representations of small integers by escalator 114. -/
def wit114 : List (ℕ × List ℤ) :=
  wit114_0

/-- Escalator 114 represents every positive integer. -/
theorem reps_114 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_114) m :=
  reps_of_certOK (B := basis114) (e := 4) (d := 46) (K := 2) (S := 3) (b := 12)
    (n₀ := 184) (t := 0) (W := wit114) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_114 (hT : TernaryFacts) : ClassOK 114 :=
  fun m hm _ => reps_114 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 115. -/
def basis115 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 115, part 0. -/
def wit115_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, 0, -1]), (30, [-1, -2, -2, -1]), (46, [-3, -4, 0, -1]), (62, [-7, -1, 0, -1]),
    (78, [-7, -2, -2, -1]), (94, [-9, -1, 0, -1]), (110, [-9, -2, -2, -1]), (142, [-7, -6, 2, -1]),
    (158, [-11, -4, 0, -1]), (174, [-11, -5, 0, -1]), (190, [-11, -1, -4, -1])]

/-- Representations of small integers by escalator 115. -/
def wit115 : List (ℕ × List ℤ) :=
  wit115_0

/-- Escalator 115 represents every positive integer. -/
theorem reps_115 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_115) m :=
  reps_of_certOK (B := basis115) (e := 4) (d := 196) (K := 1) (S := 2) (b := 12)
    (n₀ := 196) (t := 0) (W := wit115) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_115 (hT : TernaryFacts) : ClassOK 115 :=
  fun m hm _ => reps_115 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 116. -/
def basis116 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 116, part 0. -/
def wit116_0 : List (ℕ × List ℤ) :=
  [(14, [-1, -1, 0, -1]), (30, [-3, -2, -1, -1]), (46, [-5, -2, -1, -1])]

/-- Representations of small integers by escalator 116. -/
def wit116 : List (ℕ × List ℤ) :=
  wit116_0

/-- Escalator 116 represents every positive integer. -/
theorem reps_116 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_116) m :=
  reps_of_certOK (B := basis116) (e := 6) (d := 50) (K := 1) (S := 2) (b := 10)
    (n₀ := 50) (t := 0) (W := wit116) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_116 (hT : TernaryFacts) : ClassOK 116 :=
  fun m hm _ => reps_116 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 117. -/
def basis117 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 117, part 0. -/
def wit117_0 : List (ℕ × List ℤ) :=
  [(14, [-1, 0, -1, 1]), (30, [-3, -2, -1, 1]), (46, [-5, -2, -1, 1]), (62, [-7, 0, -1, 1]),
    (78, [-7, -1, -2, 1]), (94, [-9, 0, -1, 1])]

/-- Representations of small integers by escalator 117. -/
def wit117 : List (ℕ × List ℤ) :=
  wit117_0

/-- Escalator 117 represents every positive integer. -/
theorem reps_117 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_117) m :=
  reps_of_certOK (B := basis117) (e := 4) (d := 108) (K := 1) (S := 2) (b := 11)
    (n₀ := 108) (t := 0) (W := wit117) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_117 (hT : TernaryFacts) : ClassOK 117 :=
  fun m hm _ => reps_117 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 118. -/
def basis118 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 118. -/
def wit118 : List (ℕ × List ℤ) :=
  []

/-- Escalator 118 represents every positive integer. -/
theorem reps_118 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_118) m :=
  reps_of_certOK (B := basis118) (e := 4) (d := 9) (K := 1) (S := 2) (b := 8)
    (n₀ := 9) (t := 0) (W := wit118) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_118 (hT : TernaryFacts) : ClassOK 118 :=
  fun m hm _ => reps_118 hT m hm

theorem classOK_of_lt_05 (hT : TernaryFacts) {j : ℕ} (h₁ : 100 ≤ j) (h₂ : j < 120)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_100 hT
  · exact classOK_101 hT
  · exact classOK_102 hT
  · exact classOK_103 hT
  · exact classOK_104 hT
  · exact classOK_105 hT
  · exact classOK_106 hT
  · exact classOK_107 hT
  · exact classOK_108 hT
  · exact classOK_109 hT
  · exact classOK_110 hT
  · exact classOK_111 hT
  · exact classOK_112 hT
  · exact classOK_113 hT
  · exact classOK_114 hT
  · exact classOK_115 hT
  · exact classOK_116 hT
  · exact classOK_117 hT
  · exact classOK_118 hT
  · exact absurd (by decide) hj

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
