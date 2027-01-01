/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 140 to 159

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 140 to 159, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 140. -/
def basis140 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 140. -/
def wit140 : List (ℕ × List ℤ) :=
  []

/-- Escalator 140 represents every positive integer. -/
theorem reps_140 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_140) m :=
  reps_of_certOK (B := basis140) (e := 4) (d := 3) (K := 1) (S := 2) (b := 6)
    (n₀ := 3) (t := 0) (W := wit140) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_140 (hT : TernaryFacts) : ClassOK 140 :=
  fun m hm _ => reps_140 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 141. -/
def basis141 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, -2], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 141, part 0. -/
def wit141_0 : List (ℕ × List ℤ) :=
  [(5, [0, -1, -1, 0]), (13, [-1, -1, -1, 1])]

/-- Representations of small integers by escalator 141. -/
def wit141 : List (ℕ × List ℤ) :=
  wit141_0

/-- Escalator 141 represents every positive integer. -/
theorem reps_141 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_141) m :=
  reps_of_certOK (B := basis141) (e := 4) (d := 21) (K := 2) (S := 3) (b := 11)
    (n₀ := 84) (t := 0) (W := wit141) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_141 (hT : TernaryFacts) : ClassOK 141 :=
  fun m hm _ => reps_141 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 142. -/
def basis142 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 142, part 0. -/
def wit142_0 : List (ℕ × List ℤ) :=
  [(10, [-2, 0, 0, -1]), (26, [-2, -2, -2, -1]), (42, [-6, 0, 0, -1])]

/-- Representations of small integers by escalator 142. -/
def wit142 : List (ℕ × List ℤ) :=
  wit142_0

/-- Escalator 142 represents every positive integer. -/
theorem reps_142 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_142) m :=
  reps_of_certOK (B := basis142) (e := 4) (d := 51) (K := 1) (S := 2) (b := 10)
    (n₀ := 51) (t := 0) (W := wit142) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_142 (hT : TernaryFacts) : ClassOK 142 :=
  fun m hm _ => reps_142 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 143. -/
def basis143 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 143. -/
def wit143 : List (ℕ × List ℤ) :=
  []

/-- Escalator 143 represents every positive integer. -/
theorem reps_143 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_143) m :=
  reps_of_certOK (B := basis143) (e := 4) (d := 3) (K := 1) (S := 2) (b := 6)
    (n₀ := 3) (t := 0) (W := wit143) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_143 (hT : TernaryFacts) : ClassOK 143 :=
  fun m hm _ => reps_143 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 144. -/
def basis144 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 144. -/
def wit144 : List (ℕ × List ℤ) :=
  []

/-- Escalator 144 represents every positive integer. -/
theorem reps_144 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_144) m :=
  reps_of_certOK (B := basis144) (e := 4) (d := 3) (K := 2) (S := 3) (b := 8)
    (n₀ := 12) (t := 0) (W := wit144) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_144 (hT : TernaryFacts) : ClassOK 144 :=
  fun m hm _ => reps_144 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 145. -/
def basis145 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 145, part 0. -/
def wit145_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (26, [-4, -1, -1, -1]), (42, [-5, -1, -2, -1]), (58, [-7, -1, 0, -1])]

/-- Representations of small integers by escalator 145. -/
def wit145 : List (ℕ × List ℤ) :=
  wit145_0

/-- Escalator 145 represents every positive integer. -/
theorem reps_145 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_145) m :=
  reps_of_certOK (B := basis145) (e := 4) (d := 60) (K := 1) (S := 2) (b := 10)
    (n₀ := 60) (t := 0) (W := wit145) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_145 (hT : TernaryFacts) : ClassOK 145 :=
  fun m hm _ => reps_145 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 146. -/
def basis146 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 146. -/
def wit146 : List (ℕ × List ℤ) :=
  []

/-- Escalator 146 represents every positive integer. -/
theorem reps_146 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_146) m :=
  reps_of_certOK (B := basis146) (e := 4) (d := 7) (K := 1) (S := 2) (b := 7)
    (n₀ := 7) (t := 0) (W := wit146) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_146 (hT : TernaryFacts) : ClassOK 146 :=
  fun m hm _ => reps_146 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 147. -/
def basis147 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 2], [0, 0, 0, 6]]

/-- Representations of small integers by escalator 147, part 0. -/
def wit147_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, -1, -1]), (26, [-3, -2, 1, -1]), (42, [-5, -2, 1, -1]), (58, [-7, -1, -1, -1]),
    (74, [-7, -3, 1, -1]), (106, [-9, -3, 1, -1]), (122, [-9, -3, -3, -1]), (138, [-11, -2, 1, -1]),
    (154, [-11, -4, -1, -1]), (170, [-11, -5, -1, -1]), (186, [-13, -2, 1, -1]),
    (202, [-13, -4, -1, -1]), (218, [-13, -5, -1, -1]), (298, [-17, -1, -1, -1]),
    (362, [-18, -3, 0, -2]), (426, [-19, -4, 3, -1]), (490, [-21, -5, -1, -1]),
    (554, [-23, -3, 1, -1]), (618, [-24, -3, -2, -2]), (682, [-24, -7, -2, -2]),
    (746, [-27, -2, 1, -1]), (874, [-29, -4, -1, -1]), (938, [-30, -3, 0, -2]),
    (1002, [-31, -3, -3, -1])]

/-- Representations of small integers by escalator 147. -/
def wit147 : List (ℕ × List ℤ) :=
  wit147_0

/-- Escalator 147 represents every positive integer. -/
theorem reps_147 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_147) m :=
  reps_of_certOK (B := basis147) (e := 4) (d := 258) (K := 2) (S := 3) (b := 15)
    (n₀ := 1032) (t := 0) (W := wit147) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_147 (hT : TernaryFacts) : ClassOK 147 :=
  fun m hm _ => reps_147 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 148. -/
def basis148 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 2], [0, 0, 0, 6]]

/-- Representations of small integers by escalator 148, part 0. -/
def wit148_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (26, [-4, -1, -1, -1]), (42, [-5, -1, -2, -1]), (58, [-7, -1, 0, -1]),
    (74, [-8, -1, -1, -1]), (106, [-9, -1, 2, -1]), (122, [-10, -3, -1, -1]),
    (138, [-11, -1, -2, -1]), (154, [-12, -1, -1, -1]), (170, [-12, -3, 1, -1]),
    (186, [-13, -1, -2, -1]), (202, [-13, -4, 0, -1]), (218, [-14, -3, -1, -1]),
    (266, [-16, -1, -1, -1]), (282, [-16, -3, 1, -1])]

/-- Representations of small integers by escalator 148. -/
def wit148 : List (ℕ × List ℤ) :=
  wit148_0

/-- Escalator 148 represents every positive integer. -/
theorem reps_148 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_148) m :=
  reps_of_certOK (B := basis148) (e := 6) (d := 294) (K := 1) (S := 2) (b := 13)
    (n₀ := 294) (t := 0) (W := wit148) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_148 (hT : TernaryFacts) : ClassOK 148 :=
  fun m hm _ => reps_148 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 149. -/
def basis149 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 149, part 0. -/
def wit149_0 : List (ℕ × List ℤ) :=
  [(10, [-1, -1, 0, -1]), (26, [-1, -2, -2, -1]), (74, [-7, -2, -2, -1])]

/-- Representations of small integers by escalator 149. -/
def wit149 : List (ℕ × List ℤ) :=
  wit149_0

/-- Escalator 149 represents every positive integer. -/
theorem reps_149 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_149) m :=
  reps_of_certOK (B := basis149) (e := 4) (d := 34) (K := 2) (S := 3) (b := 12)
    (n₀ := 136) (t := 0) (W := wit149) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_149 (hT : TernaryFacts) : ClassOK 149 :=
  fun m hm _ => reps_149 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 150. -/
def basis150 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 150, part 0. -/
def wit150_0 : List (ℕ × List ℤ) :=
  [(10, [-1, 0, -1, -1]), (26, [-4, -1, 0, -1]), (42, [-5, -2, -1, -1]), (58, [-7, 0, -1, -1])]

/-- Representations of small integers by escalator 150. -/
def wit150 : List (ℕ × List ℤ) :=
  wit150_0

/-- Escalator 150 represents every positive integer. -/
theorem reps_150 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_150) m :=
  reps_of_certOK (B := basis150) (e := 4) (d := 69) (K := 1) (S := 2) (b := 11)
    (n₀ := 69) (t := 0) (W := wit150) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_150 (hT : TernaryFacts) : ClassOK 150 :=
  fun m hm _ => reps_150 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 151. -/
def basis151 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 151, part 0. -/
def wit151_0 : List (ℕ × List ℤ) :=
  [(10, [-1, 0, 0, -1]), (26, [-4, 0, -1, -1]), (42, [-5, -2, 0, -1]), (58, [-7, 0, 0, -1]),
    (74, [-8, 0, -1, -1])]

/-- Representations of small integers by escalator 151. -/
def wit151 : List (ℕ × List ℤ) :=
  wit151_0

/-- Escalator 151 represents every positive integer. -/
theorem reps_151 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_151) m :=
  reps_of_certOK (B := basis151) (e := 6) (d := 78) (K := 1) (S := 2) (b := 11)
    (n₀ := 78) (t := 0) (W := wit151) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_151 (hT : TernaryFacts) : ClassOK 151 :=
  fun m hm _ => reps_151 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 152. -/
def basis152 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 152. -/
def wit152 : List (ℕ × List ℤ) :=
  []

/-- Escalator 152 represents every positive integer. -/
theorem reps_152 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_152) m :=
  reps_of_certOK (B := basis152) (e := 4) (d := 9) (K := 1) (S := 2) (b := 8)
    (n₀ := 9) (t := 0) (W := wit152) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_152 (hT : TernaryFacts) : ClassOK 152 :=
  fun m hm _ => reps_152 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 153. -/
def basis153 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 153. -/
def wit153 : List (ℕ × List ℤ) :=
  []

/-- Escalator 153 represents every positive integer. -/
theorem reps_153 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_153) m :=
  reps_of_certOK (B := basis153) (e := 4) (d := 5) (K := 1) (S := 2) (b := 7)
    (n₀ := 5) (t := 0) (W := wit153) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_153 (hT : TernaryFacts) : ClassOK 153 :=
  fun m hm _ => reps_153 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 154. -/
def basis154 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 154. -/
def wit154 : List (ℕ × List ℤ) :=
  []

/-- Escalator 154 represents every positive integer. -/
theorem reps_154 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_154) m :=
  reps_of_certOK (B := basis154) (e := 4) (d := 8) (K := 1) (S := 2) (b := 8)
    (n₀ := 8) (t := 0) (W := wit154) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_154 (hT : TernaryFacts) : ClassOK 154 :=
  fun m hm _ => reps_154 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 155. -/
def basis155 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 155, part 0. -/
def wit155_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, -1, -1])]

/-- Representations of small integers by escalator 155. -/
def wit155 : List (ℕ × List ℤ) :=
  wit155_0

/-- Escalator 155 represents every positive integer. -/
theorem reps_155 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_155) m :=
  reps_of_certOK (B := basis155) (e := 4) (d := 26) (K := 2) (S := 3) (b := 11)
    (n₀ := 104) (t := 0) (W := wit155) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_155 (hT : TernaryFacts) : ClassOK 155 :=
  fun m hm _ => reps_155 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 156. -/
def basis156 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 3], [0, 0, -1, 2], [0, 0, 0, 6]]

/-- Representations of small integers by escalator 156, part 0. -/
def wit156_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, 0, -1]), (26, [-4, -1, 0, -1]), (42, [-4, -1, 2, -1]), (58, [-6, -3, 0, -1]),
    (74, [-8, -1, 0, -1]), (106, [-8, -4, -2, -1]), (122, [-10, -3, 0, -1]),
    (138, [-10, -3, 2, -1]), (154, [-12, -1, 0, -1]), (170, [-12, -1, 2, -1]),
    (186, [-12, -4, -2, -1]), (202, [-12, -5, -2, -1]), (218, [-14, -3, 0, -1]),
    (266, [-16, -1, 0, -1]), (282, [-16, -1, 2, -1]), (298, [-16, -4, -2, -1]),
    (314, [-16, -5, -2, -1]), (490, [-20, -5, -4, -1]), (746, [-26, -6, 0, -1]),
    (970, [-30, -6, 0, -1]), (1002, [-30, -7, -2, -1]), (1258, [-34, -7, -2, -1])]

/-- Representations of small integers by escalator 156. -/
def wit156 : List (ℕ × List ℤ) :=
  wit156_0

/-- Escalator 156 represents every positive integer. -/
theorem reps_156 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_156) m :=
  reps_of_certOK (B := basis156) (e := 4) (d := 330) (K := 2) (S := 3) (b := 15)
    (n₀ := 1320) (t := 0) (W := wit156) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_156 (hT : TernaryFacts) : ClassOK 156 :=
  fun m hm _ => reps_156 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 157. -/
def basis157 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 157, part 0. -/
def wit157_0 : List (ℕ × List ℤ) :=
  [(10, [0, -1, 0, -1]), (26, [-4, -1, 0, -1])]

/-- Representations of small integers by escalator 157. -/
def wit157 : List (ℕ × List ℤ) :=
  wit157_0

/-- Escalator 157 represents every positive integer. -/
theorem reps_157 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_157) m :=
  reps_of_certOK (B := basis157) (e := 6) (d := 38) (K := 1) (S := 2) (b := 10)
    (n₀ := 38) (t := 0) (W := wit157) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_157 (hT : TernaryFacts) : ClassOK 157 :=
  fun m hm _ => reps_157 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 158. -/
def basis158 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 3]]

/-- Representations of small integers by escalator 158, part 0. -/
def wit158_0 : List (ℕ × List ℤ) :=
  [(10, [0, 0, 0, -1]), (26, [-4, 0, 0, -1]), (42, [-5, -1, -1, 1]), (58, [-5, -3, -1, 1]),
    (74, [-8, 0, 0, -1])]

/-- Representations of small integers by escalator 158. -/
def wit158 : List (ℕ × List ℤ) :=
  wit158_0

/-- Escalator 158 represents every positive integer. -/
theorem reps_158 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_158) m :=
  reps_of_certOK (B := basis158) (e := 4) (d := 87) (K := 1) (S := 2) (b := 11)
    (n₀ := 87) (t := 0) (W := wit158) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_158 (hT : TernaryFacts) : ClassOK 158 :=
  fun m hm _ => reps_158 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 159. -/
def basis159 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 159. -/
def wit159 : List (ℕ × List ℤ) :=
  []

/-- Escalator 159 represents every positive integer. -/
theorem reps_159 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_159) m :=
  reps_of_certOK (B := basis159) (e := 4) (d := 10) (K := 2) (S := 3) (b := 10)
    (n₀ := 40) (t := 0) (W := wit159) hT.reps_123 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_159 (hT : TernaryFacts) : ClassOK 159 :=
  fun m hm _ => reps_159 hT m hm

theorem classOK_of_lt_07 (hT : TernaryFacts) {j : ℕ} (h₁ : 140 ≤ j) (h₂ : j < 160)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_140 hT
  · exact classOK_141 hT
  · exact classOK_142 hT
  · exact classOK_143 hT
  · exact classOK_144 hT
  · exact classOK_145 hT
  · exact classOK_146 hT
  · exact classOK_147 hT
  · exact classOK_148 hT
  · exact classOK_149 hT
  · exact classOK_150 hT
  · exact classOK_151 hT
  · exact classOK_152 hT
  · exact classOK_153 hT
  · exact classOK_154 hT
  · exact classOK_155 hT
  · exact classOK_156 hT
  · exact classOK_157 hT
  · exact classOK_158 hT
  · exact classOK_159 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
