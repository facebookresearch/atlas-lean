/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 120 to 139

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 120 to 139, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 120. -/
def basis120 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 120, part 0. -/
def wit120_0 : List (ℕ × List ℤ) :=
  [(14, [-1, 0, 0, -1]), (30, [-3, -2, 0, -1]), (46, [-5, -2, 0, -1]), (62, [-7, 0, 0, -1]),
    (78, [-4, -1, -2, -2]), (94, [-9, 0, 0, -1]), (110, [-7, -3, -3, -1]), (142, [-11, -2, 0, -1]),
    (158, [-11, -3, -1, 1]), (174, [-9, -5, -3, -1]), (190, [-13, -2, 0, -1])]

/-- Representations of small integers by escalator 120. -/
def wit120 : List (ℕ × List ℤ) :=
  wit120_0

/-- Escalator 120 represents every positive integer. -/
theorem reps_120 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_120) m :=
  reps_of_certOK (B := basis120) (e := 4) (d := 204) (K := 1) (S := 2) (b := 12)
    (n₀ := 204) (t := 0) (W := wit120) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_120 (hT : TernaryFacts) : ClassOK 120 :=
  fun m hm _ => reps_120 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 121. -/
def basis121 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 121. -/
def wit121 : List (ℕ × List ℤ) :=
  []

/-- Escalator 121 represents every positive integer. -/
theorem reps_121 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_121) m :=
  reps_of_certOK (B := basis121) (e := 4) (d := 13) (K := 1) (S := 2) (b := 8)
    (n₀ := 13) (t := 0) (W := wit121) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_121 (hT : TernaryFacts) : ClassOK 121 :=
  fun m hm _ => reps_121 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 122. -/
def basis122 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 122, part 0. -/
def wit122_0 : List (ℕ × List ℤ) :=
  [(14, [0, -2, -1, -1])]

/-- Representations of small integers by escalator 122. -/
def wit122 : List (ℕ × List ℤ) :=
  wit122_0

/-- Escalator 122 represents every positive integer. -/
theorem reps_122 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_122) m :=
  reps_of_certOK (B := basis122) (e := 4) (d := 20) (K := 1) (S := 2) (b := 9)
    (n₀ := 20) (t := 0) (W := wit122) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_122 (hT : TernaryFacts) : ClassOK 122 :=
  fun m hm _ => reps_122 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 123. -/
def basis123 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, -1], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 123. -/
def wit123 : List (ℕ × List ℤ) :=
  []

/-- Escalator 123 represents every positive integer. -/
theorem reps_123 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_123) m :=
  reps_of_certOK (B := basis123) (e := 4) (d := 12) (K := 1) (S := 2) (b := 8)
    (n₀ := 12) (t := 0) (W := wit123) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_123 (hT : TernaryFacts) : ClassOK 123 :=
  fun m hm _ => reps_123 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 124. -/
def basis124 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 124, part 0. -/
def wit124_0 : List (ℕ × List ℤ) :=
  [(14, [0, -1, -1, -1]), (30, [-4, -1, -1, -1])]

/-- Representations of small integers by escalator 124. -/
def wit124 : List (ℕ × List ℤ) :=
  wit124_0

/-- Escalator 124 represents every positive integer. -/
theorem reps_124 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_124) m :=
  reps_of_certOK (B := basis124) (e := 4) (d := 44) (K := 1) (S := 2) (b := 10)
    (n₀ := 44) (t := 0) (W := wit124) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_124 (hT : TernaryFacts) : ClassOK 124 :=
  fun m hm _ => reps_124 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 125. -/
def basis125 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 125, part 0. -/
def wit125_0 : List (ℕ × List ℤ) :=
  [(14, [0, -1, 0, -1]), (30, [-4, -1, 0, -1]), (46, [-4, -3, 0, -1]), (62, [-6, -2, -1, 1]),
    (78, [-8, -1, 0, -1]), (94, [-8, -3, 0, -1]), (110, [-8, -4, -1, -1]), (142, [-10, -3, -2, -1]),
    (158, [-12, -1, 0, -1]), (174, [-12, -3, 0, -1])]

/-- Representations of small integers by escalator 125. -/
def wit125 : List (ℕ × List ℤ) :=
  wit125_0

/-- Escalator 125 represents every positive integer. -/
theorem reps_125 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_125) m :=
  reps_of_certOK (B := basis125) (e := 4) (d := 188) (K := 1) (S := 2) (b := 12)
    (n₀ := 188) (t := 0) (W := wit125) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_125 (hT : TernaryFacts) : ClassOK 125 :=
  fun m hm _ => reps_125 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 126. -/
def basis126 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 126. -/
def wit126 : List (ℕ × List ℤ) :=
  []

/-- Escalator 126 represents every positive integer. -/
theorem reps_126 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_126) m :=
  reps_of_certOK (B := basis126) (e := 4) (d := 12) (K := 1) (S := 2) (b := 8)
    (n₀ := 12) (t := 0) (W := wit126) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_126 (hT : TernaryFacts) : ClassOK 126 :=
  fun m hm _ => reps_126 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 127. -/
def basis127 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 127, part 0. -/
def wit127_0 : List (ℕ × List ℤ) :=
  [(14, [0, -1, -1, -1]), (30, [-4, -1, -1, -1]), (46, [-4, -3, 1, -1]), (62, [-6, -3, -1, -1]),
    (78, [-8, -1, -1, -1]), (94, [-8, -3, 1, -1]), (110, [-8, -2, -3, -1]), (142, [-10, -4, 1, -1]),
    (158, [-12, -1, -1, -1]), (174, [-12, -3, 1, -1])]

/-- Representations of small integers by escalator 127. -/
def wit127 : List (ℕ × List ℤ) :=
  wit127_0

/-- Escalator 127 represents every positive integer. -/
theorem reps_127 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_127) m :=
  reps_of_certOK (B := basis127) (e := 4) (d := 180) (K := 1) (S := 2) (b := 12)
    (n₀ := 180) (t := 0) (W := wit127) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_127 (hT : TernaryFacts) : ClassOK 127 :=
  fun m hm _ => reps_127 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 128. -/
def basis128 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 128, part 0. -/
def wit128_0 : List (ℕ × List ℤ) :=
  [(14, [0, -1, -1, -1]), (30, [-4, -1, -1, -1]), (46, [-2, -2, -3, -1])]

/-- Representations of small integers by escalator 128. -/
def wit128 : List (ℕ × List ℤ) :=
  wit128_0

/-- Escalator 128 represents every positive integer. -/
theorem reps_128 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_128) m :=
  reps_of_certOK (B := basis128) (e := 6) (d := 50) (K := 1) (S := 2) (b := 10)
    (n₀ := 50) (t := 0) (W := wit128) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_128 (hT : TernaryFacts) : ClassOK 128 :=
  fun m hm _ => reps_128 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 129. -/
def basis129 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 129, part 0. -/
def wit129_0 : List (ℕ × List ℤ) :=
  [(14, [0, -1, 0, -1]), (30, [-4, -1, 0, -1]), (46, [-4, -2, -2, -1]), (62, [-6, -3, 0, -1]),
    (78, [-8, -1, 0, -1]), (94, [-8, -2, -2, -1]), (110, [-8, -3, 2, -1]), (142, [-8, -1, -3, -2]),
    (158, [-12, -1, 0, -1]), (174, [-12, -2, -2, -1]), (190, [-12, -3, 2, -1]),
    (206, [-12, -3, -1, -2])]

/-- Representations of small integers by escalator 129. -/
def wit129 : List (ℕ × List ℤ) :=
  wit129_0

/-- Escalator 129 represents every positive integer. -/
theorem reps_129 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_129) m :=
  reps_of_certOK (B := basis129) (e := 4) (d := 212) (K := 1) (S := 2) (b := 12)
    (n₀ := 212) (t := 0) (W := wit129) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_129 (hT : TernaryFacts) : ClassOK 129 :=
  fun m hm _ => reps_129 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 130. -/
def basis130 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 130, part 0. -/
def wit130_0 : List (ℕ × List ℤ) :=
  [(14, [0, -1, 0, -1]), (30, [-4, -1, 0, -1]), (46, [-4, -3, -1, -1]), (110, [-6, -6, 0, -1]),
    (174, [-12, -3, -1, -1])]

/-- Representations of small integers by escalator 130. -/
def wit130 : List (ℕ × List ℤ) :=
  wit130_0

/-- Escalator 130 represents every positive integer. -/
theorem reps_130 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_130) m :=
  reps_of_certOK (B := basis130) (e := 4) (d := 54) (K := 2) (S := 3) (b := 12)
    (n₀ := 216) (t := 0) (W := wit130) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_130 (hT : TernaryFacts) : ClassOK 130 :=
  fun m hm _ => reps_130 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 131. -/
def basis131 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 131, part 0. -/
def wit131_0 : List (ℕ × List ℤ) :=
  [(14, [0, 0, -1, -1]), (30, [-4, 0, -1, -1]), (46, [-4, -2, -2, -1])]

/-- Representations of small integers by escalator 131. -/
def wit131 : List (ℕ × List ℤ) :=
  wit131_0

/-- Escalator 131 represents every positive integer. -/
theorem reps_131 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_131) m :=
  reps_of_certOK (B := basis131) (e := 4) (d := 52) (K := 1) (S := 2) (b := 10)
    (n₀ := 52) (t := 0) (W := wit131) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_131 (hT : TernaryFacts) : ClassOK 131 :=
  fun m hm _ => reps_131 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 132. -/
def basis132 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 132, part 0. -/
def wit132_0 : List (ℕ × List ℤ) :=
  [(14, [0, 0, 0, -1]), (30, [-4, 0, 0, -1]), (46, [-2, -2, -2, 1]), (62, [-6, 0, -2, -1]),
    (78, [-8, 0, 0, -1]), (94, [-6, -4, -2, -1]), (110, [-8, -4, 0, -1]), (142, [-10, -2, -2, 1]),
    (158, [-12, 0, 0, -1]), (174, [-10, -3, -3, 1]), (190, [-12, -4, 0, -1]),
    (206, [-12, -3, -3, -1])]

/-- Representations of small integers by escalator 132. -/
def wit132 : List (ℕ × List ℤ) :=
  wit132_0

/-- Escalator 132 represents every positive integer. -/
theorem reps_132 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_132) m :=
  reps_of_certOK (B := basis132) (e := 4) (d := 220) (K := 1) (S := 2) (b := 12)
    (n₀ := 220) (t := 0) (W := wit132) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_132 (hT : TernaryFacts) : ClassOK 132 :=
  fun m hm _ => reps_132 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 133. -/
def basis133 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 133. -/
def wit133 : List (ℕ × List ℤ) :=
  []

/-- Escalator 133 represents every positive integer. -/
theorem reps_133 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_133) m :=
  reps_of_certOK (B := basis133) (e := 4) (d := 14) (K := 2) (S := 3) (b := 10)
    (n₀ := 56) (t := 0) (W := wit133) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_133 (hT : TernaryFacts) : ClassOK 133 :=
  fun m hm _ => reps_133 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 134. -/
def basis134 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, -2], [0, -1, 1, -1], [0, 0, 0, -3]]

/-- Representations of small integers by escalator 134, part 0. -/
def wit134_0 : List (ℕ × List ℤ) :=
  [(5, [0, -2, -1, -1]), (13, [-1, -2, -2, -2])]

/-- Representations of small integers by escalator 134. -/
def wit134 : List (ℕ × List ℤ) :=
  wit134_0

/-- Escalator 134 represents every positive integer. -/
theorem reps_134 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_134) m :=
  reps_of_certOK (B := basis134) (e := 4) (d := 21) (K := 2) (S := 3) (b := 11)
    (n₀ := 84) (t := 0) (W := wit134) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_134 (hT : TernaryFacts) : ClassOK 134 :=
  fun m hm _ => reps_134 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 135. -/
def basis135 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 0], [0, -1, 1, 0], [0, 0, 0, -1]]

/-- Representations of small integers by escalator 135. -/
def wit135 : List (ℕ × List ℤ) :=
  []

/-- Escalator 135 represents every positive integer. -/
theorem reps_135 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_135) m :=
  reps_of_certOK (B := basis135) (e := 4) (d := 3) (K := 1) (S := 2) (b := 6)
    (n₀ := 3) (t := 0) (W := wit135) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_135 (hT : TernaryFacts) : ClassOK 135 :=
  fun m hm _ => reps_135 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 136. -/
def basis136 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 136. -/
def wit136 : List (ℕ × List ℤ) :=
  []

/-- Escalator 136 represents every positive integer. -/
theorem reps_136 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_136) m :=
  reps_of_certOK (B := basis136) (e := 2) (d := 3) (K := 1) (S := 2) (b := 3)
    (n₀ := 3) (t := 0) (W := wit136) hT.reps_1_23 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_136 (hT : TernaryFacts) : ClassOK 136 :=
  fun m hm _ => reps_136 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 137. -/
def basis137 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 2], [0, 0, 0, 6]]

/-- Representations of small integers by escalator 137, part 0. -/
def wit137_0 : List (ℕ × List ℤ) :=
  [(10, [-2, -1, -1, -1]), (26, [-4, -2, -1, -1]), (42, [-6, -1, -1, -1]), (58, [-7, -2, 0, -1]),
    (74, [-8, -2, -1, -1]), (106, [-10, -1, -1, -1]), (122, [-10, -3, 1, -1]),
    (138, [-11, -3, 0, -1])]

/-- Representations of small integers by escalator 137. -/
def wit137 : List (ℕ × List ℤ) :=
  wit137_0

/-- Escalator 137 represents every positive integer. -/
theorem reps_137 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_137) m :=
  reps_of_certOK (B := basis137) (e := 6) (d := 150) (K := 1) (S := 2) (b := 12)
    (n₀ := 150) (t := 0) (W := wit137) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_137 (hT : TernaryFacts) : ClassOK 137 :=
  fun m hm _ => reps_137 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 138. -/
def basis138 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 2], [0, 0, 0, 6]]

/-- Representations of small integers by escalator 138, part 0. -/
def wit138_0 : List (ℕ × List ℤ) :=
  [(10, [-2, -1, 0, -1]), (26, [-4, -2, 0, -1]), (42, [-6, -1, 0, -1]), (58, [-6, -1, 0, -2]),
    (74, [-8, -2, 0, -1]), (106, [-10, -1, 0, -1]), (122, [-10, -1, 0, -2]),
    (138, [-10, -4, -2, -1]), (154, [-12, -2, 0, -1]), (170, [-12, -3, -2, -1]),
    (346, [-18, -1, 0, -2]), (602, [-24, -3, -2, -1])]

/-- Representations of small integers by escalator 138. -/
def wit138 : List (ℕ × List ℤ) :=
  wit138_0

/-- Escalator 138 represents every positive integer. -/
theorem reps_138 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_138) m :=
  reps_of_certOK (B := basis138) (e := 4) (d := 186) (K := 2) (S := 3) (b := 14)
    (n₀ := 744) (t := 0) (W := wit138) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_138 (hT : TernaryFacts) : ClassOK 138 :=
  fun m hm _ => reps_138 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 139. -/
def basis139 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 139. -/
def wit139 : List (ℕ × List ℤ) :=
  []

/-- Escalator 139 represents every positive integer. -/
theorem reps_139 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_139) m :=
  reps_of_certOK (B := basis139) (e := 4) (d := 3) (K := 1) (S := 2) (b := 6)
    (n₀ := 3) (t := 0) (W := wit139) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_139 (hT : TernaryFacts) : ClassOK 139 :=
  fun m hm _ => reps_139 hT m hm

theorem classOK_of_lt_06 (hT : TernaryFacts) {j : ℕ} (h₁ : 120 ≤ j) (h₂ : j < 140)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_120 hT
  · exact classOK_121 hT
  · exact classOK_122 hT
  · exact classOK_123 hT
  · exact classOK_124 hT
  · exact classOK_125 hT
  · exact classOK_126 hT
  · exact classOK_127 hT
  · exact classOK_128 hT
  · exact classOK_129 hT
  · exact classOK_130 hT
  · exact classOK_131 hT
  · exact classOK_132 hT
  · exact classOK_133 hT
  · exact classOK_134 hT
  · exact classOK_135 hT
  · exact classOK_136 hT
  · exact classOK_137 hT
  · exact classOK_138 hT
  · exact classOK_139 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
