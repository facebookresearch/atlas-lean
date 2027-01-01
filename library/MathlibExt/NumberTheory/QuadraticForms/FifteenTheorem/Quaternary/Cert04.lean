/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Common

/-!
# Universality certificates for the escalators 80 to 99

Certificates in the sense of `MathlibExt.NumberTheory.FifteenTheorem.Quaternary.certOK`
for the quaternary escalators numbered 80 to 99, checked by `decide +kernel`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 80. -/
def basis080 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 80. -/
def wit080 : List (ℕ × List ℤ) :=
  []

/-- Escalator 80 represents every positive integer. -/
theorem reps_080 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_080) m :=
  reps_of_certOK (B := basis080) (e := 4) (d := 14) (K := 2) (S := 3) (b := 10)
    (n₀ := 56) (t := 0) (W := wit080) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_080 (hT : TernaryFacts) : ClassOK 80 :=
  fun m hm _ => reps_080 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 81. -/
def basis081 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 81, part 0. -/
def wit081_0 : List (ℕ × List ℤ) :=
  [(14, [-3, -1, 0, -1]), (30, [-5, -1, 0, -1]), (46, [-5, -2, -2, -1]), (62, [-6, -3, -1, -2])]

/-- Representations of small integers by escalator 81. -/
def wit081 : List (ℕ × List ℤ) :=
  wit081_0

/-- Escalator 81 represents every positive integer. -/
theorem reps_081 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_081) m :=
  reps_of_certOK (B := basis081) (e := 4) (d := 68) (K := 1) (S := 2) (b := 11)
    (n₀ := 68) (t := 0) (W := wit081) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_081 (hT : TernaryFacts) : ClassOK 81 :=
  fun m hm _ => reps_081 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 82. -/
def basis082 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 82. -/
def wit082 : List (ℕ × List ℤ) :=
  []

/-- Escalator 82 represents every positive integer. -/
theorem reps_082 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_082) m :=
  reps_of_certOK (B := basis082) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit082) hT.reps_1_25 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_082 (hT : TernaryFacts) : ClassOK 82 :=
  fun m hm _ => reps_082 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 83. -/
def basis083 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, -3], [0, 0, -1, 2]]

/-- Representations of small integers by escalator 83, part 0. -/
def wit083_0 : List (ℕ × List ℤ) :=
  [(10, [-2, -1, -1, 0]), (15, [-3, -1, -1, 0]), (35, [-2, -3, -2, -1]), (65, [-7, 0, -2, 0]),
    (115, [-10, -1, -2, -1]), (165, [-12, -2, -2, -1]), (190, [-13, -2, -2, -1]),
    (215, [-12, -3, -4, -1]), (265, [-15, -2, -3, -2]), (290, [-16, -3, -2, 0])]

/-- Representations of small integers by escalator 83. -/
def wit083 : List (ℕ × List ℤ) :=
  wit083_0

/-- Escalator 83 represents every positive integer. -/
theorem reps_083 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_083) m :=
  reps_of_certOK (B := basis083) (e := 2) (d := 80) (K := 2) (S := 3) (b := 6)
    (n₀ := 320) (t := 0) (W := wit083) hT.reps_125 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_083 (hT : TernaryFacts) : ClassOK 83 :=
  fun m hm _ => reps_083 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 84. -/
def basis084 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 84, part 0. -/
def wit084_0 : List (ℕ × List ℤ) :=
  [(14, [-3, 0, 0, -1]), (30, [-5, 0, 0, -1]), (46, [-4, -1, -2, -2]), (62, [-7, -2, 0, -1])]

/-- Representations of small integers by escalator 84. -/
def wit084 : List (ℕ × List ℤ) :=
  wit084_0

/-- Escalator 84 represents every positive integer. -/
theorem reps_084 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_084) m :=
  reps_of_certOK (B := basis084) (e := 4) (d := 76) (K := 1) (S := 2) (b := 11)
    (n₀ := 76) (t := 0) (W := wit084) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_084 (hT : TernaryFacts) : ClassOK 84 :=
  fun m hm _ => reps_084 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 85. -/
def basis085 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 85. -/
def wit085 : List (ℕ × List ℤ) :=
  []

/-- Escalator 85 represents every positive integer. -/
theorem reps_085 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_085) m :=
  reps_of_certOK (B := basis085) (e := 4) (d := 5) (K := 1) (S := 2) (b := 7)
    (n₀ := 5) (t := 0) (W := wit085) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_085 (hT : TernaryFacts) : ClassOK 85 :=
  fun m hm _ => reps_085 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 86. -/
def basis086 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, -1, 0], [0, -1, 1, 0], [0, 0, 0, -1]]

/-- Representations of small integers by escalator 86. -/
def wit086 : List (ℕ × List ℤ) :=
  []

/-- Escalator 86 represents every positive integer. -/
theorem reps_086 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_086) m :=
  reps_of_certOK (B := basis086) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit086) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_086 (hT : TernaryFacts) : ClassOK 86 :=
  fun m hm _ => reps_086 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 87. -/
def basis087 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 87, part 0. -/
def wit087_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -2, -1, -1])]

/-- Representations of small integers by escalator 87. -/
def wit087 : List (ℕ × List ℤ) :=
  wit087_0

/-- Escalator 87 represents every positive integer. -/
theorem reps_087 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_087) m :=
  reps_of_certOK (B := basis087) (e := 6) (d := 18) (K := 1) (S := 2) (b := 9)
    (n₀ := 18) (t := 0) (W := wit087) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_087 (hT : TernaryFacts) : ClassOK 87 :=
  fun m hm _ => reps_087 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 88. -/
def basis088 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 88, part 0. -/
def wit088_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -2, 0, -1]), (30, [-2, -1, 2, -1]), (46, [-6, -2, 0, -1]), (62, [-6, -1, 2, -1]),
    (78, [-6, -4, -2, -1])]

/-- Representations of small integers by escalator 88. -/
def wit088 : List (ℕ × List ℤ) :=
  wit088_0

/-- Escalator 88 represents every positive integer. -/
theorem reps_088 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_088) m :=
  reps_of_certOK (B := basis088) (e := 4) (d := 84) (K := 1) (S := 2) (b := 11)
    (n₀ := 84) (t := 0) (W := wit088) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_088 (hT : TernaryFacts) : ClassOK 88 :=
  fun m hm _ => reps_088 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 89. -/
def basis089 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]

/-- Representations of small integers by escalator 89. -/
def wit089 : List (ℕ × List ℤ) :=
  []

/-- Escalator 89 represents every positive integer. -/
theorem reps_089 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_089) m :=
  reps_of_certOK (B := basis089) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit089) hT.reps_1_26 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_089 (hT : TernaryFacts) : ClassOK 89 :=
  fun m hm _ => reps_089 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 90. -/
def basis090 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 90. -/
def wit090 : List (ℕ × List ℤ) :=
  []

/-- Escalator 90 represents every positive integer. -/
theorem reps_090 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_090) m :=
  reps_of_certOK (B := basis090) (e := 4) (d := 4) (K := 1) (S := 2) (b := 7)
    (n₀ := 4) (t := 0) (W := wit090) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_090 (hT : TernaryFacts) : ClassOK 90 :=
  fun m hm _ => reps_090 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 91. -/
def basis091 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 91, part 0. -/
def wit091_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, -1, -1]), (30, [-4, -2, 0, -1]), (46, [-6, -1, -1, -1]), (62, [-6, -3, -1, -1]),
    (78, [-8, -2, 0, -1])]

/-- Representations of small integers by escalator 91. -/
def wit091 : List (ℕ × List ℤ) :=
  wit091_0

/-- Escalator 91 represents every positive integer. -/
theorem reps_091 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_091) m :=
  reps_of_certOK (B := basis091) (e := 4) (d := 92) (K := 1) (S := 2) (b := 11)
    (n₀ := 92) (t := 0) (W := wit091) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_091 (hT : TernaryFacts) : ClassOK 91 :=
  fun m hm _ => reps_091 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 92. -/
def basis092 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 92, part 0. -/
def wit092_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, -1, -1])]

/-- Representations of small integers by escalator 92. -/
def wit092 : List (ℕ × List ℤ) :=
  wit092_0

/-- Escalator 92 represents every positive integer. -/
theorem reps_092 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_092) m :=
  reps_of_certOK (B := basis092) (e := 4) (d := 28) (K := 1) (S := 2) (b := 9)
    (n₀ := 28) (t := 0) (W := wit092) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_092 (hT : TernaryFacts) : ClassOK 92 :=
  fun m hm _ => reps_092 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 93. -/
def basis093 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 93, part 0. -/
def wit093_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, 0, -1]), (30, [-4, 0, -1, 1]), (46, [-6, -1, 0, -1]), (62, [-6, -3, 0, -1]),
    (78, [-8, 0, -1, 1]), (94, [-8, -1, -2, 1]), (110, [-10, -1, 0, -1])]

/-- Representations of small integers by escalator 93. -/
def wit093 : List (ℕ × List ℤ) :=
  wit093_0

/-- Escalator 93 represents every positive integer. -/
theorem reps_093 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_093) m :=
  reps_of_certOK (B := basis093) (e := 4) (d := 124) (K := 1) (S := 2) (b := 11)
    (n₀ := 124) (t := 0) (W := wit093) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_093 (hT : TernaryFacts) : ClassOK 93 :=
  fun m hm _ => reps_093 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 94. -/
def basis094 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]

/-- Representations of small integers by escalator 94. -/
def wit094 : List (ℕ × List ℤ) :=
  []

/-- Escalator 94 represents every positive integer. -/
theorem reps_094 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_094) m :=
  reps_of_certOK (B := basis094) (e := 4) (d := 8) (K := 1) (S := 2) (b := 8)
    (n₀ := 8) (t := 0) (W := wit094) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_094 (hT : TernaryFacts) : ClassOK 94 :=
  fun m hm _ => reps_094 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 95. -/
def basis095 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 95, part 0. -/
def wit095_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, -1, -1]), (30, [-4, -2, -1, -1]), (46, [-6, -1, -1, -1]), (62, [-6, -3, 1, -1]),
    (78, [-8, -2, -1, -1]), (94, [-8, -1, -1, -2]), (110, [-10, -1, -1, -1])]

/-- Representations of small integers by escalator 95. -/
def wit095 : List (ℕ × List ℤ) :=
  wit095_0

/-- Escalator 95 represents every positive integer. -/
theorem reps_095 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_095) m :=
  reps_of_certOK (B := basis095) (e := 4) (d := 116) (K := 1) (S := 2) (b := 11)
    (n₀ := 116) (t := 0) (W := wit095) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_095 (hT : TernaryFacts) : ClassOK 95 :=
  fun m hm _ => reps_095 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 96. -/
def basis096 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 96, part 0. -/
def wit096_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, -1, -1]), (30, [-4, -2, -1, -1])]

/-- Representations of small integers by escalator 96. -/
def wit096 : List (ℕ × List ℤ) :=
  wit096_0

/-- Escalator 96 represents every positive integer. -/
theorem reps_096 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_096) m :=
  reps_of_certOK (B := basis096) (e := 6) (d := 34) (K := 1) (S := 2) (b := 10)
    (n₀ := 34) (t := 0) (W := wit096) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_096 (hT : TernaryFacts) : ClassOK 96 :=
  fun m hm _ => reps_096 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 97. -/
def basis097 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 2], [0, 0, -1, 1], [0, 0, 0, 4]]

/-- Representations of small integers by escalator 97, part 0. -/
def wit097_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, 0, -1]), (30, [-4, -2, 0, -1]), (46, [-6, -1, 0, -1]), (62, [-6, -2, -2, -1]),
    (78, [-8, -2, 0, -1]), (94, [-8, -1, 2, -1]), (110, [-10, -1, 0, -1]), (142, [-10, -3, 2, -1])]

/-- Representations of small integers by escalator 97. -/
def wit097 : List (ℕ × List ℤ) :=
  wit097_0

/-- Escalator 97 represents every positive integer. -/
theorem reps_097 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_097) m :=
  reps_of_certOK (B := basis097) (e := 4) (d := 148) (K := 1) (S := 2) (b := 12)
    (n₀ := 148) (t := 0) (W := wit097) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_097 (hT : TernaryFacts) : ClassOK 97 :=
  fun m hm _ => reps_097 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 98. -/
def basis098 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 1], [0, 0, -1, 0], [0, 0, 0, 2]]

/-- Representations of small integers by escalator 98, part 0. -/
def wit098_0 : List (ℕ × List ℤ) :=
  [(14, [-2, -1, 0, -1]), (30, [-4, -2, 0, -1]), (94, [-8, -2, -2, -1])]

/-- Representations of small integers by escalator 98. -/
def wit098 : List (ℕ × List ℤ) :=
  wit098_0

/-- Escalator 98 represents every positive integer. -/
theorem reps_098 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_098) m :=
  reps_of_certOK (B := basis098) (e := 4) (d := 38) (K := 2) (S := 3) (b := 12)
    (n₀ := 152) (t := 0) (W := wit098) hT.reps_124 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_098 (hT : TernaryFacts) : ClassOK 98 :=
  fun m hm _ => reps_098 hT m hm

/-- Columns `u₁, u₂, u₃, w` of the certificate of escalator 99. -/
def basis099 : List (List ℤ) :=
  [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, -1], [0, 0, -1, 1]]

/-- Representations of small integers by escalator 99, part 0. -/
def wit099_0 : List (ℕ × List ℤ) :=
  [(5, [-1, 0, -1, 0])]

/-- Representations of small integers by escalator 99. -/
def wit099 : List (ℕ × List ℤ) :=
  wit099_0

/-- Escalator 99 represents every positive integer. -/
theorem reps_099 (hT : TernaryFacts) (m : ℕ) (hm : 0 < m) :
    Represents (ofList 4 escalator4_099) m :=
  reps_of_certOK (B := basis099) (e := 4) (d := 10) (K := 1) (S := 2) (b := 8)
    (n₀ := 10) (t := 0) (W := wit099) hT.reps_126 (by decide +kernel) m hm
    (Nat.pos_iff_ne_zero.mp hm)

theorem classOK_099 (hT : TernaryFacts) : ClassOK 99 :=
  fun m hm _ => reps_099 hT m hm

theorem classOK_of_lt_04 (hT : TernaryFacts) {j : ℕ} (h₁ : 80 ≤ j) (h₂ : j < 100)
    (hj : j ∉ hard4) : ClassOK j := by
  interval_cases j
  · exact classOK_080 hT
  · exact classOK_081 hT
  · exact classOK_082 hT
  · exact classOK_083 hT
  · exact classOK_084 hT
  · exact classOK_085 hT
  · exact classOK_086 hT
  · exact classOK_087 hT
  · exact classOK_088 hT
  · exact classOK_089 hT
  · exact classOK_090 hT
  · exact classOK_091 hT
  · exact classOK_092 hT
  · exact classOK_093 hT
  · exact classOK_094 hT
  · exact classOK_095 hT
  · exact classOK_096 hT
  · exact classOK_097 hT
  · exact classOK_098 hT
  · exact classOK_099 hT

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
