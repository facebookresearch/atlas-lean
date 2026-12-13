/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Square and nonsquare dyadic pencils with zero discriminant
-/
namespace DyadicCayleyPencils
open Finset Polynomial
private abbrev I :=
  Fin 7

private def m (i : I) : ℕ :=
  i.val + 2

private def q (i : I) : ℕ :=
  2 ^ (m i)

private abbrev R (i : I) :=
  ZMod (q i)

private instance instDyadicModulus (i : I) : NeZero (q i) :=
  ⟨by unfold q; positivity⟩

private abbrev J :=
  Fin 4

private def delta (i : I) (j : J) : R i :=
  (j.val * 2 ^ i.val : ℕ)

private def g (i : I) (b : R i) : ℕ :=
  b.val.gcd (q i)

private def oddPart (i : I) (b : R i) : R i :=
  if b = 0 then 1 else (b.val / g i b : ℕ)

private def fact {i : I} (b z : R i) : ℕ :=
  if g i b ∣ z.val then g i b else 0

private def kernel {i : I} (b : R i) : Finset (R i) :=
  univ.filter fun c => b * c = 0

private def fiber {i : I} (b z : R i) : Finset (R i) :=
  univ.filter fun c => b * c = z

private def count0 : Array ℕ :=
  #[8, 2, 4, 2]

private def count1 : Array ℕ :=
  #[20, 4, 8, 4, 12, 4, 8, 4]

private def count2 : Array ℕ :=
  #[48, 8, 16, 8, 24, 8, 16, 8, 32, 8, 16, 8, 24, 8, 16, 8]

private def count3 : Array ℕ :=
  #[112, 16, 32, 16, 48, 16, 32, 16, 64, 16, 32, 16, 48, 16, 32, 16, 80, 16, 32, 16, 48,
    16, 32, 16, 64, 16, 32, 16, 48, 16, 32, 16]

private def count4 : Array ℕ :=
  #[256, 32, 64, 32, 96, 32, 64, 32, 128, 32, 64, 32, 96, 32, 64, 32, 160, 32, 64, 32, 96,
    32, 64, 32, 128, 32, 64, 32, 96, 32, 64, 32, 192, 32, 64, 32, 96, 32, 64, 32, 128, 32,
    64, 32, 96, 32, 64, 32, 160, 32, 64, 32, 96, 32, 64, 32, 128, 32, 64, 32, 96, 32, 64,
    32]

private def count5 : Array ℕ :=
  #[576, 64, 128, 64, 192, 64, 128, 64, 256, 64, 128, 64, 192, 64, 128, 64, 320, 64, 128,
    64, 192, 64, 128, 64, 256, 64, 128, 64, 192, 64, 128, 64, 384, 64, 128, 64, 192, 64,
    128, 64, 256, 64, 128, 64, 192, 64, 128, 64, 320, 64, 128, 64, 192, 64, 128, 64, 256,
    64, 128, 64, 192, 64, 128, 64, 448, 64, 128, 64, 192, 64, 128, 64, 256, 64, 128, 64,
    192, 64, 128, 64, 320, 64, 128, 64, 192, 64, 128, 64, 256, 64, 128, 64, 192, 64, 128,
    64, 384, 64, 128, 64, 192, 64, 128, 64, 256, 64, 128, 64, 192, 64, 128, 64, 320, 64,
    128, 64, 192, 64, 128, 64, 256, 64, 128, 64, 192, 64, 128, 64]

private def count6 : Array ℕ :=
  #[1280, 128, 256, 128, 384, 128, 256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 640,
    128, 256, 128, 384, 128, 256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 768, 128,
    256, 128, 384, 128, 256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 640, 128, 256,
    128, 384, 128, 256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 896, 128, 256, 128,
    384, 128, 256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 640, 128, 256, 128, 384,
    128, 256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 768, 128, 256, 128, 384, 128,
    256, 128, 512, 128, 256, 128, 384, 128, 256, 128, 640, 128, 256, 128, 384, 128, 256,
    128, 512, 128, 256, 128, 384, 128, 256, 128, 1024, 128, 256, 128, 384, 128, 256, 128,
    512, 128, 256, 128, 384, 128, 256, 128, 640, 128, 256, 128, 384, 128, 256, 128, 512,
    128, 256, 128, 384, 128, 256, 128, 768, 128, 256, 128, 384, 128, 256, 128, 512, 128,
    256, 128, 384, 128, 256, 128, 640, 128, 256, 128, 384, 128, 256, 128, 512, 128, 256,
    128, 384, 128, 256, 128, 896, 128, 256, 128, 384, 128, 256, 128, 512, 128, 256, 128,
    384, 128, 256, 128, 640, 128, 256, 128, 384, 128, 256, 128, 512, 128, 256, 128, 384,
    128, 256, 128, 768, 128, 256, 128, 384, 128, 256, 128, 512, 128, 256, 128, 384, 128,
    256, 128, 640, 128, 256, 128, 384, 128, 256, 128, 512, 128, 256, 128, 384, 128, 256,
    128]

private def hist {i : I} (z : R i) : ℕ :=
  (#[count0, count1, count2, count3, count4, count5, count6][i.val]!).getD z.val 0

private def sumAt {i : I} (j : J) : ℕ :=
  ∑ a : R i, hist (-(a * a) - delta i j)

private def value (i : I) (j : J) : ℕ :=
  ![![40, 24, 24, 40], ![320, 192, 320, 192], ![2816, 2304, 2304, 2816],
      ![22528, 18432, 22528, 18432], ![188416, 172032, 172032, 188416],
      ![1507328, 1376256, 1507328, 1376256], ![12320768, 11796480, 11796480, 12320768]]
    i j

private def slot {i : I} (x : R i) : ℕ :=
  x.val / 2

private def unitCert (i : I) (b : R i) : Prop :=
  let u := oddPart i b
  b = (g i b : R i) * u ∧ u * u⁻¹ = 1 ∧ (kernel b).card = g i b

private instance instDyadicKernel (i : I) (b : R i) : Decidable (unitCert i b) := by
  unfold unitCert; infer_instance

private def counts (i : I) : Prop :=
  (∀ b : R i, unitCert i b) ∧
    (∀ y : R i, hist y = ∑ b : R i, fact b y) ∧
      (∀ j : J, 2 ^ (m i - 1) * sumAt (i := i) j = value i j) ∧
        (∀ x : R i,
            slot x < 2 ^ (m i - 1) ∧
              (x.val % 2 = 0 ↔ x = 2 * (slot x : R i)) ∧ (x * x).val % 4 = x.val % 2) ∧
          (∀ h : Fin (2 ^ (m i - 1)), slot (i := i) (2 * (h.val : R i)) = h.val) ∧
            (∀ h : R i, h ^ 2 = ((slot (2 * h) : ℕ) : R i) ^ 2) ∧
              (∀ z : R i,
                  4 * z = 0 ↔ ∃ j : J, delta i j = z ∧ ∀ l : J, delta i l = z → l = j) ∧
                (∀ j : J, delta i j = 0 ↔ j = 0)

private instance instDyadicCounts (i : I) : Decidable (counts i) := by
  unfold counts
  infer_instance

private lemma part0x0 :
    ∀ a : Fin 4,
      let b : R 0 := (0 + a.val : ℕ)
      unitCert 0 b ∧ hist b = ∑ u : R 0, fact u b :=
  by decide +kernel

private lemma first0 (z : R 0) : unitCert 0 z ∧ hist z = ∑ b : R 0, fact b z := by
  have blocks (k : Fin 1) (a : Fin 4) :
    let b : R 0 := (4 * k.val + a.val : ℕ)
    unitCert 0 b ∧ hist b = ∑ u : R 0, fact u b := by
    fin_cases k
    · exact part0x0 a
  have zlt : z.val < 4 := z.val_lt
  have e := blocks ⟨z.val / 4, by omega⟩ ⟨z.val % 4, by omega⟩
  change unitCert 0 ((4 * (z.val / 4) + z.val % 4 : ℕ) : R 0) ∧ _ at e
  rw [show 4 * (z.val / 4) + z.val % 4 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape0 : counts 0 :=
  ⟨fun b => (first0 b).1, fun y => (first0 y).2, by decide +kernel⟩

private lemma part1x0 :
    ∀ a : Fin 8,
      let b : R 1 := (0 + a.val : ℕ)
      unitCert 1 b ∧ hist b = ∑ u : R 1, fact u b :=
  by decide +kernel

private lemma first1 (z : R 1) : unitCert 1 z ∧ hist z = ∑ b : R 1, fact b z := by
  have blocks (k : Fin 1) (a : Fin 8) :
    let b : R 1 := (8 * k.val + a.val : ℕ)
    unitCert 1 b ∧ hist b = ∑ u : R 1, fact u b := by
    fin_cases k
    · exact part1x0 a
  have zlt : z.val < 8 := z.val_lt
  have e := blocks ⟨z.val / 8, by omega⟩ ⟨z.val % 8, by omega⟩
  change unitCert 1 ((8 * (z.val / 8) + z.val % 8 : ℕ) : R 1) ∧ _ at e
  rw [show 8 * (z.val / 8) + z.val % 8 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape1 : counts 1 :=
  ⟨fun b => (first1 b).1, fun y => (first1 y).2, by decide +kernel⟩

private lemma part2x0 :
    ∀ a : Fin 16,
      let b : R 2 := (0 + a.val : ℕ)
      unitCert 2 b ∧ hist b = ∑ u : R 2, fact u b :=
  by decide +kernel

private lemma first2 (z : R 2) : unitCert 2 z ∧ hist z = ∑ b : R 2, fact b z := by
  have blocks (k : Fin 1) (a : Fin 16) :
    let b : R 2 := (16 * k.val + a.val : ℕ)
    unitCert 2 b ∧ hist b = ∑ u : R 2, fact u b := by
    fin_cases k
    · exact part2x0 a
  have zlt : z.val < 16 := z.val_lt
  have e := blocks ⟨z.val / 16, by omega⟩ ⟨z.val % 16, by omega⟩
  change unitCert 2 ((16 * (z.val / 16) + z.val % 16 : ℕ) : R 2) ∧ _ at e
  rw [show 16 * (z.val / 16) + z.val % 16 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape2 : counts 2 :=
  ⟨fun b => (first2 b).1, fun y => (first2 y).2, by decide +kernel⟩

private lemma part3x0 :
    ∀ a : Fin 16,
      let b : R 3 := (0 + a.val : ℕ)
      unitCert 3 b ∧ hist b = ∑ u : R 3, fact u b :=
  by decide +kernel

private lemma part3x1 :
    ∀ a : Fin 16,
      let b : R 3 := (16 + a.val : ℕ)
      unitCert 3 b ∧ hist b = ∑ u : R 3, fact u b :=
  by decide +kernel

private lemma first3 (z : R 3) : unitCert 3 z ∧ hist z = ∑ b : R 3, fact b z := by
  have blocks (k : Fin 2) (a : Fin 16) :
    let b : R 3 := (16 * k.val + a.val : ℕ)
    unitCert 3 b ∧ hist b = ∑ u : R 3, fact u b := by
    fin_cases k
    · exact part3x0 a
    · exact part3x1 a
  have zlt : z.val < 32 := z.val_lt
  have e := blocks ⟨z.val / 16, by omega⟩ ⟨z.val % 16, by omega⟩
  change unitCert 3 ((16 * (z.val / 16) + z.val % 16 : ℕ) : R 3) ∧ _ at e
  rw [show 16 * (z.val / 16) + z.val % 16 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape3 : counts 3 :=
  ⟨fun b => (first3 b).1, fun y => (first3 y).2, by decide +kernel⟩

private lemma part4x0 :
    ∀ a : Fin 16,
      let b : R 4 := (0 + a.val : ℕ)
      unitCert 4 b ∧ hist b = ∑ u : R 4, fact u b :=
  by decide +kernel

private lemma part4x1 :
    ∀ a : Fin 16,
      let b : R 4 := (16 + a.val : ℕ)
      unitCert 4 b ∧ hist b = ∑ u : R 4, fact u b :=
  by decide +kernel

private lemma part4x2 :
    ∀ a : Fin 16,
      let b : R 4 := (32 + a.val : ℕ)
      unitCert 4 b ∧ hist b = ∑ u : R 4, fact u b :=
  by decide +kernel

private lemma part4x3 :
    ∀ a : Fin 16,
      let b : R 4 := (48 + a.val : ℕ)
      unitCert 4 b ∧ hist b = ∑ u : R 4, fact u b :=
  by decide +kernel

private lemma first4 (z : R 4) : unitCert 4 z ∧ hist z = ∑ b : R 4, fact b z := by
  have blocks (k : Fin 4) (a : Fin 16) :
    let b : R 4 := (16 * k.val + a.val : ℕ)
    unitCert 4 b ∧ hist b = ∑ u : R 4, fact u b := by
    fin_cases k
    · exact part4x0 a
    · exact part4x1 a
    · exact part4x2 a
    · exact part4x3 a
  have zlt : z.val < 64 := z.val_lt
  have e := blocks ⟨z.val / 16, by omega⟩ ⟨z.val % 16, by omega⟩
  change unitCert 4 ((16 * (z.val / 16) + z.val % 16 : ℕ) : R 4) ∧ _ at e
  rw [show 16 * (z.val / 16) + z.val % 16 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape4 : counts 4 :=
  ⟨fun b => (first4 b).1, fun y => (first4 y).2, by decide +kernel⟩

private lemma part5x0 :
    ∀ a : Fin 16,
      let b : R 5 := (0 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x1 :
    ∀ a : Fin 16,
      let b : R 5 := (16 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x2 :
    ∀ a : Fin 16,
      let b : R 5 := (32 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x3 :
    ∀ a : Fin 16,
      let b : R 5 := (48 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x4 :
    ∀ a : Fin 16,
      let b : R 5 := (64 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x5 :
    ∀ a : Fin 16,
      let b : R 5 := (80 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x6 :
    ∀ a : Fin 16,
      let b : R 5 := (96 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma part5x7 :
    ∀ a : Fin 16,
      let b : R 5 := (112 + a.val : ℕ)
      unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b :=
  by decide +kernel

private lemma first5 (z : R 5) : unitCert 5 z ∧ hist z = ∑ b : R 5, fact b z := by
  have blocks (k : Fin 8) (a : Fin 16) :
    let b : R 5 := (16 * k.val + a.val : ℕ)
    unitCert 5 b ∧ hist b = ∑ u : R 5, fact u b := by
    fin_cases k
    · exact part5x0 a
    · exact part5x1 a
    · exact part5x2 a
    · exact part5x3 a
    · exact part5x4 a
    · exact part5x5 a
    · exact part5x6 a
    · exact part5x7 a
  have zlt : z.val < 128 := z.val_lt
  have e := blocks ⟨z.val / 16, by omega⟩ ⟨z.val % 16, by omega⟩
  change unitCert 5 ((16 * (z.val / 16) + z.val % 16 : ℕ) : R 5) ∧ _ at e
  rw [show 16 * (z.val / 16) + z.val % 16 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape5 : counts 5 :=
  ⟨fun b => (first5 b).1, fun y => (first5 y).2, by decide +kernel⟩

private lemma part6x0 :
    ∀ a : Fin 16,
      let b : R 6 := (0 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x1 :
    ∀ a : Fin 16,
      let b : R 6 := (16 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x2 :
    ∀ a : Fin 16,
      let b : R 6 := (32 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x3 :
    ∀ a : Fin 16,
      let b : R 6 := (48 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x4 :
    ∀ a : Fin 16,
      let b : R 6 := (64 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x5 :
    ∀ a : Fin 16,
      let b : R 6 := (80 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x6 :
    ∀ a : Fin 16,
      let b : R 6 := (96 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x7 :
    ∀ a : Fin 16,
      let b : R 6 := (112 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x8 :
    ∀ a : Fin 16,
      let b : R 6 := (128 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x9 :
    ∀ a : Fin 16,
      let b : R 6 := (144 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x10 :
    ∀ a : Fin 16,
      let b : R 6 := (160 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x11 :
    ∀ a : Fin 16,
      let b : R 6 := (176 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x12 :
    ∀ a : Fin 16,
      let b : R 6 := (192 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x13 :
    ∀ a : Fin 16,
      let b : R 6 := (208 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x14 :
    ∀ a : Fin 16,
      let b : R 6 := (224 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma part6x15 :
    ∀ a : Fin 16,
      let b : R 6 := (240 + a.val : ℕ)
      unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b :=
  by decide +kernel

private lemma first6 (z : R 6) : unitCert 6 z ∧ hist z = ∑ b : R 6, fact b z := by
  have blocks (k : Fin 16) (a : Fin 16) :
    let b : R 6 := (16 * k.val + a.val : ℕ)
    unitCert 6 b ∧ hist b = ∑ u : R 6, fact u b := by
    fin_cases k
    · exact part6x0 a
    · exact part6x1 a
    · exact part6x2 a
    · exact part6x3 a
    · exact part6x4 a
    · exact part6x5 a
    · exact part6x6 a
    · exact part6x7 a
    · exact part6x8 a
    · exact part6x9 a
    · exact part6x10 a
    · exact part6x11 a
    · exact part6x12 a
    · exact part6x13 a
    · exact part6x14 a
    · exact part6x15 a
  have zlt : z.val < 256 := z.val_lt
  have e := blocks ⟨z.val / 16, by omega⟩ ⟨z.val % 16, by omega⟩
  change unitCert 6 ((16 * (z.val / 16) + z.val % 16 : ℕ) : R 6) ∧ _ at e
  rw [show 16 * (z.val / 16) + z.val % 16 = z.val by
  omega, ZMod.natCast_zmod_val] at e
  exact e

private lemma shape6 : counts 6 :=
  ⟨fun b => (first6 b).1, fun y => (first6 y).2, by decide +kernel⟩

private lemma info (i : I) : counts i := by
  fin_cases i
  · exact shape0
  · exact shape1
  · exact shape2
  · exact shape3
  · exact shape4
  · exact shape5
  · exact shape6

private lemma fiberSize {i : I} (b z : R i) : (fiber b z).card = fact b z := by
  have h := (info i).1 b; let d := g i b; let u := oddPart i b
  by_cases hd : d ∣ z.val
  · obtain ⟨k, hk⟩ := hd; let s : R i := u⁻¹ * (k : ℕ)
    have e : b * s = z := by
      calc
        b * s = (d : R i) * (u * u⁻¹) * (k : ℕ) := by rw [h.1]; dsimp only [s, u, d]; ring
        _ = z := by rw [h.2.1, mul_one, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
    have f : fiber b z = (kernel b).image (· + s) := by
      ext x; simp only [fiber, kernel, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · intro p; exact ⟨x - s, by rw [mul_sub, p, e, sub_self], sub_add_cancel ..⟩
      · rintro ⟨y, hy, rfl⟩; rw [mul_add, hy, zero_add, e]
    rw [f, card_image_of_injective _ (add_left_injective s), h.2.2, fact,
      ite_eq_left (show g i b ∣ z.val from ⟨k, hk⟩)]
  · have f : fiber b z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro x hx
      have y := (mem_filter.mp hx).2; apply hd; rw [← y, ZMod.val_mul]
      exact
        (Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)).mpr
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)
    rw [f, card_empty, fact, ite_eq_right hd]

private def traceZero (i : I) (j : J) : Finset (R i × R i × R i) :=
  univ.filter fun z => -(z.1 * z.1) - z.2.1 * z.2.2 = delta i j

private lemma traceSize (i : I) (j : J) : (traceZero i j).card = sumAt (i := i) j := by
  change (univ.filter _).card = _; rw [Finset.card_filter, Fintype.sum_prod_type]
  unfold sumAt; apply sum_congr rfl; intro a _; rw [(info i).2.1, Fintype.sum_prod_type]
  apply sum_congr rfl; intro b _; rw [← fiberSize, fiber, Finset.card_filter]
  apply sum_congr rfl; intro c _
  change
    (if -(a * a) - b * c = delta i j then 1 else 0) =
      (if b * c = -(a * a) - delta i j then 1 else 0)
  congr 1
  exact propext ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

private abbrev Mat (i : I) :=
  Matrix (Fin 2) (Fin 2) (R i)

private def tr {i : I} (T : Mat i) : R i :=
  T 0 0 + T 1 1

private def dd {i : I} (T : Mat i) : R i :=
  T 0 0 * T 1 1 - T 0 1 * T 1 0

private def dh {i : I} (T : Mat i) : R i :=
  dd T - (slot (tr T) : R i) ^ 2

private def disc {i : I} (T : Mat i) : R i :=
  (tr T) ^ 2 - 4 * dd T

private noncomputable def poly {i : I} (T : Mat i) : (R i)[X] :=
  X ^ 2 - C (tr T) * X + C (dd T)

private def phase {i : I} (T : Mat i) (j : J) : Prop :=
  (tr T).val % 2 = 0 ∧ dh T = delta i j

private instance instDyadicPhase {i : I} (T : Mat i) (j : J) : Decidable (phase T j) := by
  unfold phase; infer_instance

private def domain (i : I) (j : J) : Finset (Mat i) :=
  univ.filter (fun T => phase T j)

private lemma tv (i : I) (x : R i) : (x.val % 2 = 0 ↔ x = 2 * (slot x : R i)) :=
  (info i).2.2.2.1 x |>.2.1

private lemma mod4 (i : I) : ∀ a : R i, (4 * a).val % 4 = 0 := by
  fin_cases i <;> decide +kernel

private lemma hasPhase (i : I) (T : Mat i) : disc T = 0 ↔ ∃! j : J, phase T j := by
  have a := info i; have hz := a.2.2.2.2.2.2.1; change (tr T) ^ 2 - 4 * dd T = 0 ↔ _
  constructor
  · intro h; have y : (tr T) ^ 2 = 4 * dd T := sub_eq_zero.mp h
    have e := congrArg (fun z : R i => z.val % 4) y
    rw [pow_two, (a.2.2.2.1 _).2.2, mod4] at e; have v := (tv i _).mp e
    have eq : 4 * dh T = 0 := by
      unfold dh
      linear_combination -y + (tr T + 2 * (slot (tr T) : R i)) * v
    obtain ⟨j, hj, hu⟩ := (hz _).mp eq
    exact ⟨j, ⟨e, hj.symm⟩, fun k hk => hu k hk.2.symm⟩
  · rintro ⟨j, hj, _⟩; have v := (tv i _).mp hj.1
    have sg : ∀ i : I, ∀ j : J, (4 : R i) * delta i j = 0 := by decide +kernel
    have g := sg i j
    rw [← hj.2] at g; unfold dh at g
    linear_combination (tr T + 2 * (slot (tr T) : R i)) * v - g

private lemma square (i : I) (T : Mat i) :
    (∃ u : R i, poly T = (X - C u) ^ 2) ↔ phase T 0 := by
  have d0 : delta i 0 = 0 := by simp [delta]
  constructor
  · rintro ⟨u, hu⟩
    have eq : poly T = X ^ 2 - C (2 * u) * X + C (u ^ 2) := by
      rw [hu]
      simp only [map_mul, map_pow, map_ofNat]; ring
    have h1 := congrArg (fun f : (R i)[X] => f.coeff 1) eq
    have h0 := congrArg (fun f : (R i)[X] => f.coeff 0) eq
    simp only [poly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X,
      coeff_C] at h1 h0
    have et : tr T = 2 * u := by simpa using h1
    have ed : dd T = u ^ 2 := by simpa using h0
    refine ⟨(tv ..).mpr ?_, ?_⟩
    · rw [et]
      have ev : ∀ x : R i, (2 * x).val % 2 = 0 := by fin_cases i <;> decide +kernel
      exact (tv ..).mp (ev u)
    · rw [dh, et, ed, ← (info i).2.2.2.2.2.1 u, sub_self, d0]
  · intro h; let u : R i := (slot (tr T) : ℕ); have v : tr T = 2 * u := (tv ..).mp h.1
    have z : dd T = u ^ 2 := sub_eq_zero.mp (h.2.trans d0); refine ⟨u, ?_⟩
    rw [poly, z, v]; simp only [map_mul, map_pow, map_ofNat]; ring

private abbrev C (i : I) :=
  Fin (2 ^ (m i - 1))

private def build (i : I) (u : C i) (z : R i × R i × R i) : Mat i :=
  let h : R i := (u.val : ℕ)
  !![h + z.1, z.2.1; z.2.2, h - z.1]

private def pieces {i : I} (T : Mat i) : R i × R i × R i :=
  (T 0 0 - (slot (tr T) : R i), T 0 1, T 1 0)

private lemma trBuild (i : I) (u : C i) (z) : tr (build i u z) = 2 * (u.val : R i) := by
  simp [build, tr]; ring

private lemma make {i : I} (u : C i) (z : R i × R i × R i) :
    (tr (build i u z)).val % 2 = 0 ∧
      slot (tr (build i u z)) = u.val ∧
        pieces (build i u z) = z ∧ dh (build i u z) = -(z.1 * z.1) - z.2.1 * z.2.2 := by
  have es : slot (2 * (u.val : R i)) = u.val := (info i).2.2.2.2.1 u
  refine ⟨(tv ..).mpr (by rw [trBuild, es]), by rw [trBuild, es], ?_, ?_⟩
  · unfold pieces; rw [trBuild, es]; simp [build]
  · rw [dh, trBuild, es]; simp [dd, build]; ring

private lemma recover {i : I} (T : Mat i) (he : (tr T).val % 2 = 0) :
    let u : C i := ⟨_, (info i).2.2.2.1 (tr T) |>.1⟩
    build i u (pieces T) = T := by
  dsimp only; have v := (tv i _).mp he; unfold tr at v; apply Matrix.ext; intro r c
  fin_cases r <;> fin_cases c <;> simp [build, pieces, tr]; linear_combination -v

private lemma size (i : I) (j : J) : (domain i j).card = value i j := by
  let es : C i × (R i × R i × R i) → Mat i := fun z => build i z.1 z.2
  have hi : Function.Injective es := by
    intro ⟨u, z⟩ ⟨v, w⟩ e; apply Prod.ext
    · apply Fin.ext
      exact
        (make u z).2.1.symm.trans
          ((congrArg (fun x : Mat i => slot (tr x)) e).trans (make v w).2.1)
    · exact (make u z).2.2.1.symm.trans ((congrArg pieces e).trans (make v w).2.2.1)
  have eq : domain i j = (((univ : Finset (C i)) ×ˢ (traceZero i j))).image es := by
    ext T; simp only [domain, mem_filter, mem_univ, true_and, mem_image, mem_product]
    constructor
    · intro h; let u : C i := ⟨_, (info i).2.2.2.1 (tr T) |>.1⟩
      have v : es (u, pieces T) = T := recover T h.1
      exact
        ⟨(u, pieces T),
          mem_filter.mpr
            ⟨mem_univ _,
              ((make u (pieces T)).2.2.2.symm.trans ((congrArg dh v).trans h.2))⟩,
          v⟩
    · rintro ⟨⟨u, z⟩, hz, rfl⟩
      exact ⟨(make u z).1, (make u z).2.2.2.trans (mem_filter.mp hz).2⟩
  rw [eq, card_image_of_injective _ hi, card_product, card_univ, Fintype.card_fin,
    traceSize]
  exact (info i).2.2.1 j

private lemma allP (i : I) :
    (univ.filter (fun T : Mat i => disc T = 0 ∧ ¬phase T 0)) =
      ({ 1, 2, 3 } : Finset J).biUnion (domain i) := by
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h, ns⟩; obtain ⟨j, hj, _⟩ := (hasPhase i T).mp h
    refine ⟨j, ?_, mem_filter.mpr ⟨mem_univ _, hj⟩⟩; fin_cases j
    · exact False.elim (ns hj)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro ⟨j, hj, hm⟩; have p := (mem_filter.mp hm).2
    have z : ∀ i : I, ∀ j : J, 4 * delta i j = 0 := by decide +kernel
    have v := (tv i _).mp p.1; have d := z i j; rw [← p.2] at d; unfold dh at d
    have hh : disc T = 0 := by
      unfold disc
      linear_combination (tr T + 2 * (slot (tr T) : R i)) * v - d
    refine ⟨hh, ?_⟩; intro hz; have eq := ((hasPhase i T).mp hh).unique p hz
    rcases hj with rfl | rfl | rfl <;> contradiction

private lemma disjointD {i : I} {j k : J} (h : j ≠ k) :
    Disjoint (domain i j) (domain i k) := by
  rw [Finset.disjoint_left]; intro T p q
  have eq : delta i j = delta i k :=
    (mem_filter.mp p).2.2.symm.trans (mem_filter.mp q).2.2
  have uniq : ∀ i : I, ∀ j k : J, delta i j = delta i k → j = k := by decide +kernel
  exact h (uniq i j k eq)

private lemma lastCount :
    (domain 6 0).card = 12320768 ∧
      (univ.filter (fun T : Mat 6 => disc T = 0 ∧ ¬phase T 0)).card = 35913728 := by
  refine ⟨(size 6 0).trans (by decide), ?_⟩
  rw [allP, Finset.card_biUnion (fun _ _ _ _ ne => disjointD ne)]; simp only [size]
  decide +kernel

private lemma recurrence (i : Fin 5) (j : J) :
    (domain ⟨i.val + 2, by omega⟩ j).card =
      3 * 2 ^ (3 * (i.val + 4) - 3) + 32 * (domain ⟨i.val, by omega⟩ j).card := by
  simp only [size]
  exact
    (by decide +kernel :
        ∀ i : Fin 5,
          ∀ j : J,
            value ⟨i.val + 2, by omega⟩ j =
              3 * 2 ^ (3 * (i.val + 4) - 3) + 32 * value ⟨i.val, by omega⟩ j)
      i j

private lemma memDomain (i : I) (j : J) (T : Mat i) : T ∈ domain i j ↔ phase T j := by
  simp [domain]

private lemma baseCounts (j : J) :
    (domain 0 j).card = (![40, 24, 24, 40] : J → ℕ) j ∧
      (domain 1 j).card = (![320, 192, 320, 192] : J → ℕ) j := by
  rw [size, size]
  exact
    (by decide +kernel :
        ∀ j : J,
          value 0 j = (![40, 24, 24, 40] : J → ℕ) j ∧
            value 1 j = (![320, 192, 320, 192] : J → ℕ) j)
      j

/-- **Vanishing Cayley hyperdeterminants and square dyadic pencils.**
Fix the identity as the first slice of a two-by-two pencil over $R=\mathbf Z/2^m\mathbf Z$,
$2\le m\le8$, and let $T$ vary over all second slices. The Cayley hyperdeterminant
is the discriminant of $P(Z)=\det(ZI-T)$. If it vanishes the trace is even.
Write the trace as $2h$. All choices of $h$ have the same square, and there is a
unique $0\le j<4$ such that $\det T-h^2=j2^{m-2}$. Exactly $j=0$ gives $P=(Z-h)^2$.

Let $C_m(j)$ count individual matrices in this class. For increasing $j$ the four
counts are $40,24,24,40$ at $m=2$ and $320,192,320,192$ at $m=3$. For $4\le m\le8$,
$C_m(j)=3\cdot2^{3m-3}+32C_{m-2}(j)$. At modulus 256 there are 12,320,768 squares
and 35,913,728 nonsquares with zero discriminant. Subtracting $hI$ reduces the
determinant test to $-a^2-bc=j2^{m-2}$; the possible products $bc$ determine the counts.

Source: Bernd Sturmfels, course notes by Silvia Adduci,
[Discriminants, resultants, and their tropicalization](https://swc-math.github.io/aws/2006/06SturmfelsLN.pdf#page=20),
§3.6, p. 20. The Cayley polynomial is the input. The dyadic square test,
counts and finite recurrence are derived here. -/
public theorem
  square_and_nonsquare_dyadic_pencils_with_vanishing_cayley_hyperdeterminant :
    let R (i : Fin 7) := ZMod (2 ^ (i.val + 2))
    let M (i : Fin 7) := Matrix (Fin 2) (Fin 2) (R i)
    let tr (i : Fin 7) (T : M i) : R i := T 0 0 + T 1 1
    let d (i : Fin 7) (T : M i) : R i := T 0 0 * T 1 1 - T 0 1 * T 1 0
    let disc (i : Fin 7) (T : M i) : R i := (tr i T) ^ 2 - 4 * d i T
    let tag (i : Fin 7) (T : M i) (j : Fin 4) : Prop :=
      (tr i T).val % 2 = 0 ∧
        d i T - (((tr i T).val / 2 : ℕ) : R i) ^ 2 = (j.val * 2 ^ i.val : ℕ)
    ∃ S : (i : Fin 7) → Fin 4 → Finset (M i),
      (∀ i j T, T ∈ S i j ↔ tag i T j) ∧
        (∀ i T, disc i T = 0 ↔ ∃! j, tag i T j) ∧
          (∀ (i : Fin 7) (T : M i),
              (∃ u : R i,
                  ((X : (R i)[X]) ^ 2 - Polynomial.C (tr i T) * X +
                      Polynomial.C (d i T)) =
                    ((Polynomial.X : Polynomial (R i)) - Polynomial.C u) ^ 2) ↔
                tag i T 0) ∧
            (∀ i, ∀ a b : R i, 2 * a = 2 * b → a ^ 2 = b ^ 2) ∧
              (∀ j,
                  (S 0 j).card = (![40, 24, 24, 40] : Fin 4 → ℕ) j ∧
                    (S 1 j).card = (![320, 192, 320, 192] : Fin 4 → ℕ) j) ∧
                (∀ i : Fin 5,
                    ∀ j,
                      (S ⟨i.val + 2, by omega⟩ j).card =
                        3 * 2 ^ (3 * (i.val + 4) - 3) +
                          32 * (S ⟨i.val, by omega⟩ j).card) ∧
                  (S 6 0).card = 12320768 ∧
                    (univ.filter (fun T : M 6 => disc 6 T = 0 ∧ T ∉ S 6 0)).card =
                      35913728 := by
  intro R M tr d disc tag
  refine
    ⟨domain, memDomain, hasPhase, square, ?_, baseCounts, recurrence, lastCount.1, ?_⟩
  · intro i a b h; have e := (info i).2.2.2.2.2.1
    exact (e a).trans ((congrArg (fun u => ((slot u : ℕ) : R i) ^ 2) h).trans (e b).symm)
  · change
      (univ.filter
            (fun T : Mat 6 =>
              DyadicCayleyPencils.disc T = 0 ∧
                T ∉ univ.filter (fun T : Mat 6 => phase T 0))).card =
        _
    simpa only [mem_filter, mem_univ, true_and] using lastCount.2


end DyadicCayleyPencils
