/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine sharp diagonal resonance ratios on supports through eighteen -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def w (n : ℕ) : ℤ :=
  ((12252240 / n : ℕ) : ℤ)

private def lo : Finset ℕ :=
  Finset.Icc 1 9

private def hi : Finset ℕ :=
  Finset.Icc 10 18

private def c (l : Finset ℕ) (n : ℕ) : ℤ :=
  ((l.filter (fun m ↦ m ∣ n)).card : ℤ)

private def den (l u : Finset ℕ) : ℤ :=
  (∑ n ∈ l, w n) + (∑ n ∈ u, w n)

private def num (l u : Finset ℕ) : ℤ :=
  (∑ n ∈ l, w n * c l n) + (∑ n ∈ u, w n * (1 + c l n))

private def a (i : Fin 4) : ℤ :=
  ![26, 57, 55, 122] i

private def b (i : Fin 4) : ℤ :=
  ![15, 31, 28, 59] i

private def a2 (i : Fin 4) : ℤ :=
  ![39, 90, 100, 43] i

private def b2 (i : Fin 4) : ℤ :=
  ![23, 49, 51, 21] i

private def first (i : Fin 4) : List (Finset ℕ) :=
  ![([{ 1, 2, 4, 8 }, { 2, 4, 8, 16 }] : List (Finset ℕ)),
      ([{ 1, 2, 4, 8, 16 }] : List (Finset ℕ)), ([{ 1, 2, 3, 4, 6, 12 }] : List (Finset ℕ)),
      ([{ 1, 2, 3, 4, 6, 8, 12 }] : List (Finset ℕ))]
    i

private def second (i : Fin 4) : List (Finset ℕ) :=
  ![([{ 1, 2, 4, 6 }, { 2, 4, 8, 12 }, { 3, 6, 12, 18 }] : List (Finset ℕ)),
      ([{ 1, 2, 4, 6, 8 }, { 2, 4, 8, 12, 16 }] : List (Finset ℕ)),
      ([{ 1, 2, 4, 6, 8, 12 }] : List (Finset ℕ)),
      ([{ 1, 2, 4, 6, 8, 12, 16 }] : List (Finset ℕ))]
    i

private def lowSet (z : ℕ) : Finset ℕ :=
  lo.filter (fun n ↦ z.testBit (n - 1) = true)

private def exc (i : Fin 4) (l : Finset ℕ) : Bool :=
  (first i ++ second i).any (fun s ↦ decide (s ∩ lo = l))

private def gain (i : Fin 4) (l : Finset ℕ) (n : ℕ) : ℤ :=
  b2 i * (w n * (1 + c l n)) - a2 i * w n

private def baseS (i : Fin 4) (l : Finset ℕ) : ℤ :=
  b2 i * (∑ n ∈ l, w n * c l n) - a2 i * (∑ n ∈ l, w n)

private def agree (i : Fin 4) (l u : Finset ℕ) : Prop :=
  if l ∪ u ∈ first i then b i * num l u = a i * den l u
  else
    if l ∪ u ∈ second i then b2 i * num l u = a2 i * den l u
    else b2 i * num l u < a2 i * den l u

private def flag (i : Fin 4) (l u : Finset ℕ) : Bool :=
  if l ∪ u ∈ first i then decide (b i * num l u = a i * den l u)
  else
    if l ∪ u ∈ second i then decide (b2 i * num l u = a2 i * den l u)
    else decide (b2 i * num l u < a2 i * den l u)

private theorem flagEq (i : Fin 4) (l u : Finset ℕ) : flag i l u = true ↔ agree i l u := by
  unfold flag agree;
  by_cases h : l ∪ u ∈ first i <;> by_cases h2 : l ∪ u ∈ second i <;> simp [h, h2]

private theorem upper (u v : Finset ℕ) (hu : u ⊆ v) (g : ℕ → ℤ) (t : ℤ) :
    (∑ n ∈ u, g n) ≤ (u.card : ℤ) * t + ∑ n ∈ v, max (g n - t) 0 := by
  calc
    _ ≤ ∑ n ∈ u, (t + max (g n - t) 0) := Finset.sum_le_sum (fun n _ ↦ by omega)
    _ = (u.card : ℤ) * t + ∑ n ∈ u, max (g n - t) 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add_right
      exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun n _ _ ↦ le_max_right _ _)

private theorem delta (i : Fin 4) (l u : Finset ℕ) :
    b2 i * num l u - a2 i * den l u = baseS i l + ∑ n ∈ u, gain i l n := by
  unfold num den baseS gain; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum];
  ring

private theorem interC {l u : Finset ℕ} (hl : l ⊆ lo) (hu : u ⊆ hi) : (l ∪ u) ∩ lo = l := by
  ext n; simp only [Finset.mem_inter, Finset.mem_union]; constructor
  · rintro ⟨h, h0⟩; rcases h with h | h
    · exact h
    · have h1 := hu h; change n ∈ Finset.Icc 10 18 at h1; change n ∈ Finset.Icc 1 9 at h0
      simp only [Finset.mem_Icc] at h0 h1; omega
  · intro h; exact ⟨Or.inl h, hl h⟩

private def threshG0 : Array ℤ :=
  #[-13069056, -35881560, -46181520, -22462440, 7147140, 7539840, 1750320, -942480, 6126120,
    6126120, 1361360, -15855840, 30630600, 49884120, 40585545, 13613600, 4764760, -29549520,
    -37522485, -19253520, 24504480, 38798760, 2450448, -765765]

private def threshG1 : Array ℤ :=
  #[20420400, 9801792, 1750320, -875160, 54114060, 72152080, 64936872, 17503200, -10890880,
    -29549520, -40023984, -19253520, 22972950, 9801792, 2227680, -816816, 22972950, 9801792,
    1750320, -1225224, 54114060, 81171090, 64936872, 17503200]

private def threshG2 : Array ℤ :=
  #[5717712, 6126120, 1361360, -15855840, 54114060, 46558512, 40585545, 13613600, 54114060,
    43648605, 36076040, -816816, 77597520, 158258100, 79639560, 27907880, -10890880,
    -29549520, -37522485, -19253520, 24504480, 8910720, 2042040, -765765]

private def threshG3 : Array ℤ :=
  #[7147140, 7001280, 1633632, -875160, 64936872, 58198140, 46383480, 16336320, 8576568,
    8168160, 1361360, -15855840, 43291248, 69837768, 54114060, 13613600, 36756720, 58198140,
    43291248, 13613600, 64936872, 129873744, 106186080, 33489456]

private def threshG4 : Array ℤ :=
  #[7147140, 6534528, 1531530, -14974960, 36756720, 58198140, 43291248, 15315300, 36756720,
    58198140, 40585545, -680680, 64936872, 129873744, 106186080, 31396365, 30630600, 46558512,
    2450448, -765765, 54114060, 108228120, 84948864, 24504480]

private def threshG5 : Array ℤ :=
  #[54114060, 108228120, 64936872, 16336320, 77597520, 158258100, 158258100, 50234184,
    -11531520, -31396365, -40023984, -19253520, 20420400, 9801792, 2227680, -816816, 20420400,
    9801792, 1750320, -1225224, 54114060, 72152080, 64936872, 17503200]

private def threshG6 : Array ℤ :=
  #[20420400, 6534528, -35315280, -16846830, 54114060, 72152080, 43291248, -720720, 54114060,
    72152080, 2450448, -816816, 77597520, 158258100, 105505400, 24504480, 5360355, 5445440,
    -35315280, -17969952, 54114060, 43648605, 36076040, -720720]

private def threshG7 : Array ℤ :=
  #[54114060, 43648605, 36076040, -875160, 77597520, 158258100, 79639560, 27907880, 54114060,
    38798760, 1633632, -816816, 77597520, 158258100, 70790720, 16336320, 77597520, 158258100,
    70790720, 15315300, 101080980, 208288080, 210330120, 42202160]

private def threshG8 : Array ℤ :=
  #[7147140, 6534528, 1361360, -15855840, 36756720, 58198140, 43291248, 13613600, 36756720,
    58198140, 36076040, -765765, 64936872, 129873744, 106186080, 27907880, 30630600, 46558512,
    36076040, -1225224, 54114060, 108228120, 84948864, 27907880]

private def threshG9 : Array ℤ :=
  #[54114060, 108228120, 70790720, 24504480, 77597520, 158258100, 158258100, 50234184,
    30630600, 9801792, 1633632, -816816, 54114060, 108228120, 64936872, 16336320, 54114060,
    108228120, 64936872, 15315300, 77597520, 158258100, 158258100, 50234184]

private def threshG10 : Array ℤ :=
  #[54114060, 108228120, 43291248, 13613600, 77597520, 158258100, 158258100, 33489456,
    77597520, 158258100, 158258100, 27907880, 101080980, 208288080, 210330120, 84744660,
    -11531520, -31396365, -40023984, -20734560, 8576568, 8910720, 2042040, -816816]

private def threshG11 : Array ℤ :=
  #[8576568, 8168160, 1531530, -1225224, 46383480, 69837768, 54114060, 15315300, 6126120,
    6534528, 1361360, -15855840, 30630600, 49884120, 43291248, 13613600, 30630600, 49884120,
    36076040, -765765, 54114060, 108228120, 91016640, 27907880]

private def threshG12 : Array ℤ :=
  #[6126120, 6126120, -33353320, -15855840, 30630600, 49884120, 40585545, -680680, 30630600,
    49884120, 40585545, -680680, 54114060, 108228120, 91016640, 31396365, 30630600, 7001280,
    1633632, -816816, 54114060, 108228120, 46383480, 16336320]

private def threshG13 : Array ℤ :=
  #[54114060, 108228120, 46383480, 15315300, 77597520, 158258100, 158258100, 35881560,
    6126120, 6534528, -33353320, -15855840, 36756720, 49884120, 43291248, -680680, 36756720,
    49884120, 2042040, -765765, 64936872, 129873744, 91016640, 20420400]

private def threshG14 : Array ℤ :=
  #[24504480, 9801792, 2042040, -1021020, 43291248, 86582496, 64936872, 20420400, 36756720,
    69837768, 54114060, 17503200, 64936872, 129873744, 127423296, 41861820, 8576568, 8168160,
    1750320, -1021020, 36756720, 69837768, 54114060, 17503200]

private def threshG15 : Array ℤ :=
  #[36756720, 69837768, 54114060, 17503200, 64936872, 129873744, 127423296, 41861820,
    30630600, 58198140, 43291248, -680680, 54114060, 108228120, 106186080, 33489456, 54114060,
    108228120, 106186080, 24504480, 77597520, 158258100, 158258100, 63303240]

private def threshG16 : Array ℤ :=
  #[6126120, 5445440, -35315280, -16846830, 30630600, 49884120, 36076040, -720720, 30630600,
    49884120, 36076040, -765765, 54114060, 108228120, 91016640, 27907880, 30630600, 38798760,
    1750320, -875160, 54114060, 108228120, 70790720, 17503200]

private def threshG17 : Array ℤ :=
  #[54114060, 108228120, 70790720, 17503200, 77597520, 158258100, 158258100, 42202160,
    30630600, 7001280, 1531530, -875160, 54114060, 108228120, 46383480, 15315300, 54114060,
    108228120, 46383480, 15315300, 77597520, 158258100, 158258100, 35881560]

private def threshG18 : Array ℤ :=
  #[54114060, 108228120, 36076040, -765765, 77597520, 158258100, 158258100, 27907880,
    77597520, 158258100, 158258100, 27907880, 101080980, 208288080, 210330120, 84744660,
    8576568, 8168160, 1750320, -1021020, 36756720, 69837768, 54114060, 17503200]

private def threshG19 : Array ℤ :=
  #[36756720, 69837768, 54114060, 17503200, 64936872, 129873744, 127423296, 41861820,
    30630600, 58198140, 43291248, 13613600, 54114060, 108228120, 106186080, 33489456,
    54114060, 108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240]

private def threshG20 : Array ℤ :=
  #[30630600, 58198140, 2450448, -765765, 54114060, 108228120, 106186080, 24504480, 54114060,
    108228120, 106186080, 24504480, 77597520, 158258100, 158258100, 63303240, 54114060,
    108228120, 106186080, 16336320, 77597520, 158258100, 158258100, 63303240]

private def threshG21 : Array ℤ :=
  #[77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660,
    -11531520, -33489456, -42882840, -20734560, 8576568, 8910720, 2042040, -875160, 8576568,
    8168160, 1750320, -1225224, 40585545, 69837768, 54114060, 17503200]

private def threshG22 : Array ℤ :=
  #[5717712, 6126120, 1361360, -15855840, 30630600, 46558512, 40585545, 13613600, 30630600,
    43648605, 36076040, -816816, 54114060, 108228120, 79639560, 27907880, 7147140, -27907880,
    -35315280, -17969952, 40585545, 58198140, 2450448, -720720]

private def threshG23 : Array ℤ :=
  #[40585545, 58198140, 2450448, -875160, 58198140, 118693575, 106186080, 24504480, 30630600,
    43648605, 1633632, -816816, 54114060, 108228120, 79639560, 16336320, 54114060, 108228120,
    79639560, 13613600, 77597520, 158258100, 158258100, 47477430]

private def threshG24 : Array ℤ :=
  #[5717712, 6126120, -33353320, -15855840, 36756720, 46558512, 40585545, -680680, 36756720,
    43648605, 2042040, -816816, 64936872, 129873744, 79639560, 20420400, 24504480, 9801792,
    2042040, -1021020, 43291248, 86582496, 64936872, 20420400]

private def threshG25 : Array ℤ :=
  #[36756720, 69837768, 54114060, 16336320, 64936872, 129873744, 127423296, 41861820,
    22972950, 9801792, 2042040, -1225224, 40585545, 81171090, 64936872, 20420400, 40585545,
    81171090, 64936872, 20420400, 64936872, 129873744, 127423296, 47477430]

private def threshG26 : Array ℤ :=
  #[30630600, 58198140, 43291248, 15315300, 54114060, 108228120, 106186080, 33489456,
    54114060, 108228120, 106186080, 31396365, 77597520, 158258100, 158258100, 63303240,
    5360355, 5445440, -35315280, -17969952, 30630600, 43648605, 36076040, -720720]

private def threshG27 : Array ℤ :=
  #[30630600, 43648605, 36076040, -875160, 54114060, 108228120, 79639560, 27907880, 30630600,
    38798760, 1633632, -816816, 54114060, 108228120, 70790720, 16336320, 54114060, 108228120,
    70790720, 15315300, 77597520, 158258100, 158258100, 42202160]

private def threshG28 : Array ℤ :=
  #[30630600, 43648605, 1361360, -15855840, 54114060, 108228120, 79639560, 13613600, 54114060,
    108228120, 79639560, 13613600, 77597520, 158258100, 158258100, 47477430, 54114060,
    108228120, 40585545, 13613600, 77597520, 158258100, 158258100, 31396365]

private def threshG29 : Array ℤ :=
  #[77597520, 158258100, 158258100, 31396365, 101080980, 208288080, 210330120, 84744660,
    8576568, 8168160, 1633632, -1021020, 36756720, 69837768, 54114060, 16336320, 36756720,
    69837768, 54114060, 15315300, 64936872, 129873744, 127423296, 41861820]

private def threshG30 : Array ℤ :=
  #[30630600, 58198140, 43291248, 13613600, 54114060, 108228120, 106186080, 33489456,
    54114060, 108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240,
    30630600, 58198140, 40585545, -680680, 54114060, 108228120, 106186080, 31396365]

private def threshG31 : Array ℤ :=
  #[54114060, 108228120, 106186080, 31396365, 77597520, 158258100, 158258100, 63303240,
    54114060, 108228120, 106186080, 16336320, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660]

private def threshG32 : Array ℤ :=
  #[5360355, -27907880, -35315280, -17969952, 26254800, 43648605, 2450448, -720720, 26254800,
    43648605, 2450448, -1021020, 46383480, 92766960, 79639560, 24504480, 7147140, 7001280,
    1633632, -875160, 30630600, 58198140, 46383480, 16336320]

private def threshG33 : Array ℤ :=
  #[30630600, 58198140, 46383480, 15315300, 54114060, 108228120, 106186080, 35881560,
    22972950, 8168160, 1750320, -14974960, 40585545, 81171090, 54114060, 17503200, 40585545,
    81171090, 54114060, 17503200, 58198140, 118693575, 118693575, 41861820]

private def threshG34 : Array ℤ :=
  #[30630600, 58198140, 40585545, -680680, 54114060, 108228120, 106186080, 31396365, 54114060,
    108228120, 106186080, 31396365, 77597520, 158258100, 158258100, 63303240, 8576568,
    7001280, 1633632, -1225224, 36756720, 69837768, 46383480, 16336320]

private def threshG35 : Array ℤ :=
  #[36756720, 69837768, 46383480, 15315300, 64936872, 129873744, 127423296, 35881560,
    24504480, 46558512, 2450448, -765765, 43291248, 86582496, 84948864, 24504480, 36756720,
    69837768, 64936872, 20420400, 64936872, 129873744, 127423296, 50234184]

private def threshG36 : Array ℤ :=
  #[22972950, 43648605, 2450448, -875160, 40585545, 81171090, 79639560, 24504480, 40585545,
    81171090, 79639560, 24504480, 64936872, 129873744, 127423296, 50234184, 30630600,
    58198140, 54114060, 16336320, 54114060, 108228120, 106186080, 41861820]

private def threshG37 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    7147140, 7001280, 1531530, -1021020, 30630600, 58198140, 46383480, 15315300, 30630600,
    58198140, 46383480, 15315300, 54114060, 108228120, 106186080, 35881560]

private def threshG38 : Array ℤ :=
  #[30630600, 58198140, 36076040, -765765, 54114060, 108228120, 106186080, 27907880, 54114060,
    108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240, 30630600,
    58198140, 40585545, -680680, 54114060, 108228120, 106186080, 31396365]

private def threshG39 : Array ℤ :=
  #[54114060, 108228120, 106186080, 31396365, 77597520, 158258100, 158258100, 63303240,
    54114060, 108228120, 106186080, 15315300, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660]

private def threshG40 : Array ℤ :=
  #[8576568, 9801792, 2042040, -816816, 36756720, 69837768, 64936872, 20420400, 36756720,
    69837768, 64936872, 20420400, 64936872, 129873744, 127423296, 50234184, 30630600,
    58198140, 54114060, 16336320, 54114060, 108228120, 106186080, 41861820]

private def threshG41 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    30630600, 58198140, 54114060, 15315300, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG42 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660,
    -12252240, -33489456, -42882840, -20734560, 8576568, 8910720, 2042040, -875160]

private def threshG43 : Array ℤ :=
  #[8576568, 8168160, 1750320, -1225224, 36756720, 69837768, 54114060, 17503200, 7147140,
    6534528, -35315280, -16846830, 36076040, 58198140, 43291248, -720720, 36076040, 58198140,
    2450448, -816816, 54114060, 108228120, 105505400, 24504480]

private def threshG44 : Array ℤ :=
  #[5360355, 5445440, -35315280, -17969952, 30630600, 43648605, 36076040, -720720, 30630600,
    43648605, 36076040, -875160, 54114060, 108228120, 79639560, 27907880, 30630600, 38798760,
    1633632, -816816, 54114060, 108228120, 70790720, 16336320]

private def threshG45 : Array ℤ :=
  #[54114060, 108228120, 70790720, 15315300, 77597520, 158258100, 158258100, 42202160,
    5717712, 5445440, -35315280, -16846830, 36756720, 46558512, 36076040, -720720, 36756720,
    38798760, 2042040, -816816, 64936872, 129873744, 70790720, 20420400]

private def threshG46 : Array ℤ :=
  #[24504480, 38798760, 2450448, -1225224, 43291248, 86582496, 70790720, 24504480, 36756720,
    72152080, 64936872, 20420400, 64936872, 129873744, 127423296, 42202160, 8576568, 8168160,
    1633632, -1021020, 36756720, 69837768, 54114060, 16336320]

private def threshG47 : Array ℤ :=
  #[36756720, 69837768, 54114060, 15315300, 64936872, 129873744, 127423296, 41861820,
    30630600, 58198140, 43291248, 13613600, 54114060, 108228120, 106186080, 33489456,
    54114060, 108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240]

private def threshG48 : Array ℤ :=
  #[7147140, -29549520, -37522485, -17969952, 36076040, 58198140, 2450448, -765765, 36076040,
    58198140, 2450448, -875160, 54114060, 108228120, 105505400, 24504480, 36076040, 58198140,
    1633632, -15855840, 54114060, 108228120, 105505400, 16336320]

private def threshG49 : Array ℤ :=
  #[54114060, 108228120, 105505400, -765765, 77597520, 158258100, 158258100, 56496440,
    30630600, 38798760, 1531530, -15855840, 54114060, 108228120, 70790720, 15315300, 54114060,
    108228120, 70790720, 15315300, 77597520, 158258100, 158258100, 42202160]

private def threshG50 : Array ℤ :=
  #[54114060, 108228120, 70790720, -765765, 77597520, 158258100, 158258100, 42202160,
    77597520, 158258100, 158258100, 42202160, 101080980, 208288080, 210330120, 84744660,
    20420400, 9801792, 2042040, -1225224, 36756720, 72152080, 64936872, 20420400]

private def threshG51 : Array ℤ :=
  #[36756720, 72152080, 64936872, 20420400, 64936872, 129873744, 127423296, 42202160,
    36076040, 72152080, 54114060, 16336320, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG52 : Array ℤ :=
  #[30630600, 58198140, 36076040, -765765, 54114060, 108228120, 106186080, 27907880, 54114060,
    108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240, 54114060,
    108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240]

private def threshG53 : Array ℤ :=
  #[77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660,
    4764760, -29549520, -37522485, -17969952, 26254800, 38798760, 2450448, -765765, 26254800,
    38798760, 2450448, -1021020, 46383480, 92766960, 70790720, 24504480]

private def threshG54 : Array ℤ :=
  #[20420400, 8168160, 1750320, -1021020, 36076040, 72152080, 54114060, 17503200, 36076040,
    72152080, 54114060, 17503200, 54114060, 108228120, 106186080, 41861820, 7147140, 7001280,
    1531530, -1021020, 30630600, 58198140, 46383480, 15315300]

private def threshG55 : Array ℤ :=
  #[30630600, 58198140, 46383480, 15315300, 54114060, 108228120, 106186080, 35881560,
    30630600, 58198140, 36076040, -765765, 54114060, 108228120, 106186080, 27907880, 54114060,
    108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240]

private def threshG56 : Array ℤ :=
  #[8576568, 7001280, 1633632, -1225224, 36756720, 69837768, 46383480, 16336320, 36756720,
    69837768, 46383480, 13613600, 64936872, 129873744, 127423296, 35881560, 24504480,
    46558512, 36076040, -875160, 43291248, 86582496, 84948864, 27907880]

private def threshG57 : Array ℤ :=
  #[36756720, 72152080, 70790720, 24504480, 64936872, 129873744, 127423296, 50234184, 8576568,
    9801792, 2042040, -816816, 36756720, 69837768, 64936872, 20420400, 36756720, 69837768,
    64936872, 20420400, 64936872, 129873744, 127423296, 50234184]

private def threshG58 : Array ℤ :=
  #[30630600, 58198140, 54114060, 16336320, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    20420400, 8168160, 1750320, -15855840, 36076040, 72152080, 54114060, 17503200]

private def threshG59 : Array ℤ :=
  #[36076040, 72152080, 54114060, 17503200, 54114060, 108228120, 106186080, 41861820,
    36076040, 72152080, 54114060, -816816, 54114060, 108228120, 106186080, 41861820, 54114060,
    108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG60 : Array ℤ :=
  #[30630600, 58198140, 36076040, -765765, 54114060, 108228120, 106186080, 27907880, 54114060,
    108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240, 54114060,
    108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240]

private def threshG61 : Array ℤ :=
  #[77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660,
    20420400, 38798760, 2450448, -875160, 36756720, 72152080, 70790720, 24504480, 36756720,
    72152080, 70790720, 24504480, 64936872, 129873744, 127423296, 50234184]

private def threshG62 : Array ℤ :=
  #[36076040, 72152080, 70790720, 20420400, 54114060, 108228120, 106186080, 42202160,
    54114060, 108228120, 106186080, 42202160, 77597520, 158258100, 158258100, 63303240,
    30630600, 58198140, 54114060, 13613600, 54114060, 108228120, 106186080, 41861820]

private def threshG63 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660]

private def threshG64 : Array ℤ :=
  #[4764760, -29549520, -40023984, -19253520, 22972950, 38798760, 2450448, -816816, 22972950,
    38798760, 2450448, -1021020, 40585545, 81171090, 70790720, 24504480, 20420400, 8168160,
    1633632, -1021020, 36076040, 72152080, 54114060, 16336320]

private def threshG65 : Array ℤ :=
  #[36076040, 72152080, 54114060, 15315300, 54114060, 108228120, 106186080, 41861820,
    22972950, 8168160, 1361360, -15855840, 40585545, 81171090, 54114060, 13613600, 40585545,
    81171090, 54114060, 13613600, 58198140, 118693575, 118693575, 41861820]

private def threshG66 : Array ℤ :=
  #[30630600, 58198140, 40585545, 13613600, 54114060, 108228120, 106186080, 31396365,
    54114060, 108228120, 106186080, 31396365, 77597520, 158258100, 158258100, 63303240,
    8576568, 6534528, 1531530, -1225224, 36756720, 69837768, 43291248, 15315300]

private def threshG67 : Array ℤ :=
  #[36756720, 69837768, 40585545, 13613600, 64936872, 129873744, 127423296, 31396365,
    24504480, 46558512, 36076040, -765765, 43291248, 86582496, 84948864, 27907880, 36756720,
    72152080, 70790720, 24504480, 64936872, 129873744, 127423296, 50234184]

private def threshG68 : Array ℤ :=
  #[22972950, 43648605, 2450448, -816816, 40585545, 81171090, 79639560, 24504480, 40585545,
    81171090, 79639560, 24504480, 64936872, 129873744, 127423296, 50234184, 30630600,
    58198140, 54114060, 16336320, 54114060, 108228120, 106186080, 41861820]

private def threshG69 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    20420400, 8168160, 1531530, -15855840, 36076040, 72152080, 54114060, 15315300, 36076040,
    72152080, 54114060, 15315300, 54114060, 108228120, 106186080, 41861820]

private def threshG70 : Array ℤ :=
  #[36076040, 72152080, 54114060, -765765, 54114060, 108228120, 106186080, 41861820, 54114060,
    108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240, 30630600,
    58198140, 40585545, 13613600, 54114060, 108228120, 106186080, 31396365]

private def threshG71 : Array ℤ :=
  #[54114060, 108228120, 106186080, 31396365, 77597520, 158258100, 158258100, 63303240,
    54114060, 108228120, 106186080, 27907880, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660]

private def threshG72 : Array ℤ :=
  #[20420400, 38798760, 2450448, -816816, 36756720, 72152080, 70790720, 24504480, 36756720,
    72152080, 70790720, 24504480, 64936872, 129873744, 127423296, 50234184, 36076040,
    72152080, 70790720, 20420400, 54114060, 108228120, 106186080, 42202160]

private def threshG73 : Array ℤ :=
  #[54114060, 108228120, 106186080, 42202160, 77597520, 158258100, 158258100, 63303240,
    30630600, 58198140, 54114060, 15315300, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG74 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660,
    6126120, 6126120, 1361360, -15855840, 26254800, 49884120, 40585545, 13613600]

private def threshG75 : Array ℤ :=
  #[26254800, 49884120, 40585545, 13613600, 46383480, 92766960, 91016640, 31396365, 20420400,
    38798760, 2042040, -816816, 36076040, 72152080, 70790720, 20420400, 36076040, 72152080,
    70790720, 20420400, 54114060, 108228120, 106186080, 42202160]

private def threshG76 : Array ℤ :=
  #[22972950, 43648605, 2042040, -875160, 40585545, 81171090, 79639560, 20420400, 40585545,
    81171090, 79639560, 20420400, 58198140, 118693575, 118693575, 47477430, 30630600,
    58198140, 54114060, 15315300, 54114060, 108228120, 106186080, 41861820]

private def threshG77 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    8576568, 9801792, 1750320, -816816, 36756720, 69837768, 64936872, 17503200, 36756720,
    69837768, 64936872, 17503200, 64936872, 129873744, 127423296, 50234184]

private def threshG78 : Array ℤ :=
  #[24504480, 46558512, 43291248, 13613600, 43291248, 86582496, 84948864, 33489456, 36756720,
    72152080, 70790720, 27907880, 64936872, 129873744, 127423296, 50234184, 22972950,
    43648605, 40585545, -680680, 40585545, 81171090, 79639560, 31396365]

private def threshG79 : Array ℤ :=
  #[40585545, 81171090, 79639560, 31396365, 64936872, 129873744, 127423296, 50234184,
    30630600, 58198140, 54114060, 20420400, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG80 : Array ℤ :=
  #[20420400, 38798760, 2042040, -875160, 36076040, 72152080, 70790720, 20420400, 36076040,
    72152080, 70790720, 20420400, 54114060, 108228120, 106186080, 42202160, 36076040,
    72152080, 70790720, 20420400, 54114060, 108228120, 106186080, 42202160]

private def threshG81 : Array ℤ :=
  #[54114060, 108228120, 106186080, 42202160, 77597520, 158258100, 158258100, 63303240,
    30630600, 58198140, 54114060, 15315300, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG82 : Array ℤ :=
  #[54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660,
    20420400, 38798760, 36076040, -765765, 36756720, 72152080, 70790720, 27907880]

private def threshG83 : Array ℤ :=
  #[36756720, 72152080, 70790720, 27907880, 64936872, 129873744, 127423296, 50234184,
    36076040, 72152080, 70790720, 27907880, 54114060, 108228120, 106186080, 42202160,
    54114060, 108228120, 106186080, 42202160, 77597520, 158258100, 158258100, 63303240]

private def threshG84 : Array ℤ :=
  #[30630600, 58198140, 54114060, 20420400, 54114060, 108228120, 106186080, 41861820,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240,
    54114060, 108228120, 106186080, 41861820, 77597520, 158258100, 158258100, 63303240]

private def threshG85 : Array ℤ :=
  #[77597520, 158258100, 158258100, 63303240, 101080980, 208288080, 210330120, 84744660]

private def thresh (n : ℕ) : ℤ :=
  let bank : Fin 86 → Array ℤ :=
    ![threshG0, threshG1, threshG2, threshG3, threshG4, threshG5, threshG6, threshG7,
      threshG8, threshG9, threshG10, threshG11, threshG12, threshG13, threshG14, threshG15,
      threshG16, threshG17, threshG18, threshG19, threshG20, threshG21, threshG22, threshG23,
      threshG24, threshG25, threshG26, threshG27, threshG28, threshG29, threshG30, threshG31,
      threshG32, threshG33, threshG34, threshG35, threshG36, threshG37, threshG38, threshG39,
      threshG40, threshG41, threshG42, threshG43, threshG44, threshG45, threshG46, threshG47,
      threshG48, threshG49, threshG50, threshG51, threshG52, threshG53, threshG54, threshG55,
      threshG56, threshG57, threshG58, threshG59, threshG60, threshG61, threshG62, threshG63,
      threshG64, threshG65, threshG66, threshG67, threshG68, threshG69, threshG70, threshG71,
      threshG72, threshG73, threshG74, threshG75, threshG76, threshG77, threshG78, threshG79,
      threshG80, threshG81, threshG82, threshG83, threshG84, threshG85];
  (bank (Fin.ofNat 86 (n / 24)))[n % 24]!

private def slack (i : Fin 4) (l : Finset ℕ) (t : ℤ) : ℤ :=
  baseS i l + ((4 + i.val - l.card : ℕ) : ℤ) * t + ∑ n ∈ hi, max (gain i l n - t) 0

private def boundOK (z : ℕ) : Prop :=
  ∀ i : Fin 4,
    exc i (lowSet z) = false →
      (lowSet z).card ≤ 4 + i.val → slack i (lowSet z) (thresh (4 * z + i.val)) < 0

private theorem boundAllC0 : ∀ t : Fin 8, boundOK (0 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC1 : ∀ t : Fin 8, boundOK (8 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC2 : ∀ t : Fin 8, boundOK (16 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC3 : ∀ t : Fin 8, boundOK (24 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC4 : ∀ t : Fin 8, boundOK (32 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC5 : ∀ t : Fin 8, boundOK (40 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC6 : ∀ t : Fin 8, boundOK (48 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC7 : ∀ t : Fin 8, boundOK (56 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC8 : ∀ t : Fin 8, boundOK (64 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC9 : ∀ t : Fin 8, boundOK (72 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC10 : ∀ t : Fin 8, boundOK (80 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC11 : ∀ t : Fin 8, boundOK (88 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC12 : ∀ t : Fin 8, boundOK (96 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC13 : ∀ t : Fin 8, boundOK (104 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC14 : ∀ t : Fin 8, boundOK (112 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC15 : ∀ t : Fin 8, boundOK (120 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC16 : ∀ t : Fin 8, boundOK (128 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC17 : ∀ t : Fin 8, boundOK (136 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC18 : ∀ t : Fin 8, boundOK (144 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC19 : ∀ t : Fin 8, boundOK (152 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC20 : ∀ t : Fin 8, boundOK (160 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC21 : ∀ t : Fin 8, boundOK (168 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC22 : ∀ t : Fin 8, boundOK (176 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC23 : ∀ t : Fin 8, boundOK (184 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC24 : ∀ t : Fin 8, boundOK (192 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC25 : ∀ t : Fin 8, boundOK (200 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC26 : ∀ t : Fin 8, boundOK (208 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC27 : ∀ t : Fin 8, boundOK (216 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC28 : ∀ t : Fin 8, boundOK (224 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC29 : ∀ t : Fin 8, boundOK (232 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC30 : ∀ t : Fin 8, boundOK (240 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC31 : ∀ t : Fin 8, boundOK (248 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC32 : ∀ t : Fin 8, boundOK (256 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC33 : ∀ t : Fin 8, boundOK (264 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC34 : ∀ t : Fin 8, boundOK (272 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC35 : ∀ t : Fin 8, boundOK (280 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC36 : ∀ t : Fin 8, boundOK (288 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC37 : ∀ t : Fin 8, boundOK (296 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC38 : ∀ t : Fin 8, boundOK (304 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC39 : ∀ t : Fin 8, boundOK (312 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC40 : ∀ t : Fin 8, boundOK (320 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC41 : ∀ t : Fin 8, boundOK (328 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC42 : ∀ t : Fin 8, boundOK (336 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC43 : ∀ t : Fin 8, boundOK (344 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC44 : ∀ t : Fin 8, boundOK (352 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC45 : ∀ t : Fin 8, boundOK (360 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC46 : ∀ t : Fin 8, boundOK (368 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC47 : ∀ t : Fin 8, boundOK (376 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC48 : ∀ t : Fin 8, boundOK (384 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC49 : ∀ t : Fin 8, boundOK (392 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC50 : ∀ t : Fin 8, boundOK (400 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC51 : ∀ t : Fin 8, boundOK (408 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC52 : ∀ t : Fin 8, boundOK (416 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC53 : ∀ t : Fin 8, boundOK (424 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC54 : ∀ t : Fin 8, boundOK (432 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC55 : ∀ t : Fin 8, boundOK (440 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC56 : ∀ t : Fin 8, boundOK (448 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC57 : ∀ t : Fin 8, boundOK (456 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC58 : ∀ t : Fin 8, boundOK (464 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC59 : ∀ t : Fin 8, boundOK (472 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC60 : ∀ t : Fin 8, boundOK (480 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC61 : ∀ t : Fin 8, boundOK (488 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC62 : ∀ t : Fin 8, boundOK (496 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAllC63 : ∀ t : Fin 8, boundOK (504 + t.val) := by
  unfold boundOK
  decide +kernel

private theorem boundAll (n : ℕ) (hn : n ≤ 511) : boundOK n := by
  let b : Fin 64 := ⟨n / 8, by omega⟩; let t : Fin 8 := Fin.ofNat 8 n;
  have h : ∀ b : Fin 64, boundOK (8 * b.val + t.val) := by
    intro b; fin_cases b
    · exact boundAllC0 t
    · exact boundAllC1 t
    · exact boundAllC2 t
    · exact boundAllC3 t
    · exact boundAllC4 t
    · exact boundAllC5 t
    · exact boundAllC6 t
    · exact boundAllC7 t
    · exact boundAllC8 t
    · exact boundAllC9 t
    · exact boundAllC10 t
    · exact boundAllC11 t
    · exact boundAllC12 t
    · exact boundAllC13 t
    · exact boundAllC14 t
    · exact boundAllC15 t
    · exact boundAllC16 t
    · exact boundAllC17 t
    · exact boundAllC18 t
    · exact boundAllC19 t
    · exact boundAllC20 t
    · exact boundAllC21 t
    · exact boundAllC22 t
    · exact boundAllC23 t
    · exact boundAllC24 t
    · exact boundAllC25 t
    · exact boundAllC26 t
    · exact boundAllC27 t
    · exact boundAllC28 t
    · exact boundAllC29 t
    · exact boundAllC30 t
    · exact boundAllC31 t
    · exact boundAllC32 t
    · exact boundAllC33 t
    · exact boundAllC34 t
    · exact boundAllC35 t
    · exact boundAllC36 t
    · exact boundAllC37 t
    · exact boundAllC38 t
    · exact boundAllC39 t
    · exact boundAllC40 t
    · exact boundAllC41 t
    · exact boundAllC42 t
    · exact boundAllC43 t
    · exact boundAllC44 t
    · exact boundAllC45 t
    · exact boundAllC46 t
    · exact boundAllC47 t
    · exact boundAllC48 t
    · exact boundAllC49 t
    · exact boundAllC50 t
    · exact boundAllC51 t
    · exact boundAllC52 t
    · exact boundAllC53 t
    · exact boundAllC54 t
    · exact boundAllC55 t
    · exact boundAllC56 t
    · exact boundAllC57 t
    · exact boundAllC58 t
    · exact boundAllC59 t
    · exact boundAllC60 t
    · exact boundAllC61 t
    · exact boundAllC62 t
    · exact boundAllC63 t
  have e : 8 * b.val + t.val = n := by change 8 * (n / 8) + n % 8 = n; omega
  exact e ▸ h b

private theorem light (z : ℕ) (hz : z ≤ 511) (i : Fin 4) (u : Finset ℕ) (hu : u ⊆ hi)
    (size : (lowSet z).card + u.card = 4 + i.val) (he : exc i (lowSet z) = false) :
    agree i (lowSet z) u := by
  let l := lowSet z; let t := thresh (4 * z + i.val);
  have hl : l ⊆ lo := Finset.filter_subset _ _
  have neg := boundAll z hz i he (by omega); change slack i l t < 0 at neg
  have rem : 4 + i.val - l.card = u.card := by change 4 + i.val - (lowSet z).card = _; omega
  unfold slack at neg; rw [rem] at neg; have le := upper u hi hu (gain i l) t
  have ne : (l ∪ u) ∉ first i ++ second i := by
    intro h
    have hx : exc i l = true :=
      List.any_eq_true.mpr ⟨l ∪ u, h, decide_eq_true (interC hl hu)⟩;
    exact Bool.noConfusion (hx.symm.trans he)
  have nf : l ∪ u ∉ first i := fun h ↦ ne (List.mem_append_left _ h)
  have ns : l ∪ u ∉ second i := fun h ↦ ne (List.mem_append_right _ h)
  change agree i l u; unfold agree; rw [ite_eq_right nf, ite_eq_right ns];
  have de := delta i l u; omega

private def highSet (z : ℕ) : Finset ℕ :=
  hi.filter (fun n ↦ z.testBit (n - 10) = true)

private def exceptional (t : ℕ) : Prop :=
  ((lowSet 36).card + (highSet t).card = 4 + 0 → flag 0 (lowSet 36) (highSet t) = true) ∧
    ((lowSet 43).card + (highSet t).card = 4 + 0 → flag 0 (lowSet 43) (highSet t) = true) ∧
      ((lowSet 138).card + (highSet t).card = 4 + 0 →
          flag 0 (lowSet 138) (highSet t) = true) ∧
        ((lowSet 139).card + (highSet t).card = 4 + 0 →
            flag 0 (lowSet 139) (highSet t) = true) ∧
          ((lowSet 138).card + (highSet t).card = 4 + 1 →
              flag 1 (lowSet 138) (highSet t) = true) ∧
            ((lowSet 139).card + (highSet t).card = 4 + 1 →
                flag 1 (lowSet 139) (highSet t) = true) ∧
              ((lowSet 171).card + (highSet t).card = 4 + 1 →
                  flag 1 (lowSet 171) (highSet t) = true) ∧
                ((lowSet 47).card + (highSet t).card = 4 + 2 →
                    flag 2 (lowSet 47) (highSet t) = true) ∧
                  ((lowSet 171).card + (highSet t).card = 4 + 2 →
                      flag 2 (lowSet 171) (highSet t) = true) ∧
                    ((lowSet 171).card + (highSet t).card = 4 + 3 →
                        flag 3 (lowSet 171) (highSet t) = true) ∧
                      ((lowSet 175).card + (highSet t).card = 4 + 3 →
                        flag 3 (lowSet 175) (highSet t) = true)

private theorem specialC0 : ∀ t : Fin 10, exceptional (0 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC1 : ∀ t : Fin 10, exceptional (10 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC2 : ∀ t : Fin 10, exceptional (20 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC3 : ∀ t : Fin 10, exceptional (30 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC4 : ∀ t : Fin 10, exceptional (40 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC5 : ∀ t : Fin 10, exceptional (50 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC6 : ∀ t : Fin 10, exceptional (60 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC7 : ∀ t : Fin 10, exceptional (70 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC8 : ∀ t : Fin 10, exceptional (80 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC9 : ∀ t : Fin 10, exceptional (90 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC10 : ∀ t : Fin 10, exceptional (100 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC11 : ∀ t : Fin 10, exceptional (110 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC12 : ∀ t : Fin 10, exceptional (120 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC13 : ∀ t : Fin 10, exceptional (130 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC14 : ∀ t : Fin 10, exceptional (140 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC15 : ∀ t : Fin 10, exceptional (150 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC16 : ∀ t : Fin 10, exceptional (160 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC17 : ∀ t : Fin 10, exceptional (170 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC18 : ∀ t : Fin 10, exceptional (180 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC19 : ∀ t : Fin 10, exceptional (190 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC20 : ∀ t : Fin 10, exceptional (200 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC21 : ∀ t : Fin 10, exceptional (210 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC22 : ∀ t : Fin 10, exceptional (220 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC23 : ∀ t : Fin 10, exceptional (230 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC24 : ∀ t : Fin 10, exceptional (240 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC25 : ∀ t : Fin 10, exceptional (250 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC26 : ∀ t : Fin 10, exceptional (260 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC27 : ∀ t : Fin 10, exceptional (270 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC28 : ∀ t : Fin 10, exceptional (280 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC29 : ∀ t : Fin 10, exceptional (290 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC30 : ∀ t : Fin 10, exceptional (300 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC31 : ∀ t : Fin 10, exceptional (310 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC32 : ∀ t : Fin 10, exceptional (320 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC33 : ∀ t : Fin 10, exceptional (330 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC34 : ∀ t : Fin 10, exceptional (340 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC35 : ∀ t : Fin 10, exceptional (350 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC36 : ∀ t : Fin 10, exceptional (360 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC37 : ∀ t : Fin 10, exceptional (370 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC38 : ∀ t : Fin 10, exceptional (380 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC39 : ∀ t : Fin 10, exceptional (390 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC40 : ∀ t : Fin 10, exceptional (400 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC41 : ∀ t : Fin 10, exceptional (410 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC42 : ∀ t : Fin 10, exceptional (420 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC43 : ∀ t : Fin 10, exceptional (430 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC44 : ∀ t : Fin 10, exceptional (440 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC45 : ∀ t : Fin 10, exceptional (450 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC46 : ∀ t : Fin 10, exceptional (460 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC47 : ∀ t : Fin 10, exceptional (470 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC48 : ∀ t : Fin 10, exceptional (480 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC49 : ∀ t : Fin 10, exceptional (490 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC50 : ∀ t : Fin 10, exceptional (500 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem specialC51 : ∀ t : Fin 2, exceptional (510 + t.val) := by
  unfold exceptional
  decide +kernel

private theorem special (n : ℕ) (hn : n ≤ 511) : exceptional n := by
  by_cases high : 510 ≤ n
  · let t : Fin 2 := ⟨n - 510, by omega⟩; have e : 510 + t.val = n := by dsimp [t]; omega
    exact e ▸ specialC51 t
  let b : Fin 51 := ⟨n / 10, by omega⟩; let t : Fin 10 := Fin.ofNat 10 n;
  have h : ∀ b : Fin 51, exceptional (10 * b.val + t.val) := by
    intro b; fin_cases b
    · exact specialC0 t
    · exact specialC1 t
    · exact specialC2 t
    · exact specialC3 t
    · exact specialC4 t
    · exact specialC5 t
    · exact specialC6 t
    · exact specialC7 t
    · exact specialC8 t
    · exact specialC9 t
    · exact specialC10 t
    · exact specialC11 t
    · exact specialC12 t
    · exact specialC13 t
    · exact specialC14 t
    · exact specialC15 t
    · exact specialC16 t
    · exact specialC17 t
    · exact specialC18 t
    · exact specialC19 t
    · exact specialC20 t
    · exact specialC21 t
    · exact specialC22 t
    · exact specialC23 t
    · exact specialC24 t
    · exact specialC25 t
    · exact specialC26 t
    · exact specialC27 t
    · exact specialC28 t
    · exact specialC29 t
    · exact specialC30 t
    · exact specialC31 t
    · exact specialC32 t
    · exact specialC33 t
    · exact specialC34 t
    · exact specialC35 t
    · exact specialC36 t
    · exact specialC37 t
    · exact specialC38 t
    · exact specialC39 t
    · exact specialC40 t
    · exact specialC41 t
    · exact specialC42 t
    · exact specialC43 t
    · exact specialC44 t
    · exact specialC45 t
    · exact specialC46 t
    · exact specialC47 t
    · exact specialC48 t
    · exact specialC49 t
    · exact specialC50 t
  have e : 10 * b.val + t.val = n := by change 10 * (n / 10) + n % 10 = n; omega
  exact e ▸ h b

private def excIds (n : ℕ) : Prop :=
  ∀ i : Fin 4,
    exc i (lowSet n) = true →
      (i = 0 ∧ n = 36) ∨
        (i = 0 ∧ n = 43) ∨
          (i = 0 ∧ n = 138) ∨
            (i = 0 ∧ n = 139) ∨
              (i = 1 ∧ n = 138) ∨
                (i = 1 ∧ n = 139) ∨
                  (i = 1 ∧ n = 171) ∨
                    (i = 2 ∧ n = 47) ∨
                      (i = 2 ∧ n = 171) ∨ (i = 3 ∧ n = 171) ∨ (i = 3 ∧ n = 175)

private theorem idsC0 : ∀ t : Fin 32, excIds (0 + t.val) := by unfold excIds; decide +kernel

private theorem idsC1 : ∀ t : Fin 32, excIds (32 + t.val) := by unfold excIds; decide +kernel

private theorem idsC2 : ∀ t : Fin 32, excIds (64 + t.val) := by unfold excIds; decide +kernel

private theorem idsC3 : ∀ t : Fin 32, excIds (96 + t.val) := by unfold excIds; decide +kernel

private theorem idsC4 : ∀ t : Fin 32, excIds (128 + t.val) := by unfold excIds; decide +kernel

private theorem idsC5 : ∀ t : Fin 32, excIds (160 + t.val) := by unfold excIds; decide +kernel

private theorem idsC6 : ∀ t : Fin 32, excIds (192 + t.val) := by unfold excIds; decide +kernel

private theorem idsC7 : ∀ t : Fin 32, excIds (224 + t.val) := by unfold excIds; decide +kernel

private theorem idsC8 : ∀ t : Fin 32, excIds (256 + t.val) := by unfold excIds; decide +kernel

private theorem idsC9 : ∀ t : Fin 32, excIds (288 + t.val) := by unfold excIds; decide +kernel

private theorem idsC10 : ∀ t : Fin 32, excIds (320 + t.val) := by
  unfold excIds
  decide +kernel

private theorem idsC11 : ∀ t : Fin 32, excIds (352 + t.val) := by
  unfold excIds
  decide +kernel

private theorem idsC12 : ∀ t : Fin 32, excIds (384 + t.val) := by
  unfold excIds
  decide +kernel

private theorem idsC13 : ∀ t : Fin 32, excIds (416 + t.val) := by
  unfold excIds
  decide +kernel

private theorem idsC14 : ∀ t : Fin 32, excIds (448 + t.val) := by
  unfold excIds
  decide +kernel

private theorem idsC15 : ∀ t : Fin 32, excIds (480 + t.val) := by
  unfold excIds
  decide +kernel

private theorem ids (n : ℕ) (hn : n ≤ 511) : excIds n := by
  let b : Fin 16 := ⟨n / 32, by omega⟩; let t : Fin 32 := Fin.ofNat 32 n;
  have h : ∀ b : Fin 16, excIds (32 * b.val + t.val) := by
    intro b; fin_cases b
    · exact idsC0 t
    · exact idsC1 t
    · exact idsC2 t
    · exact idsC3 t
    · exact idsC4 t
    · exact idsC5 t
    · exact idsC6 t
    · exact idsC7 t
    · exact idsC8 t
    · exact idsC9 t
    · exact idsC10 t
    · exact idsC11 t
    · exact idsC12 t
    · exact idsC13 t
    · exact idsC14 t
    · exact idsC15 t
  have e : 32 * b.val + t.val = n := by change 32 * (n / 32) + n % 32 = n; omega
  exact e ▸ h b

private theorem heavy (z : ℕ) (hz : z ≤ 511) (i : Fin 4) (t : ℕ) (ht : t ≤ 511)
    (size : (lowSet z).card + (highSet t).card = 4 + i.val) (yes : exc i (lowSet z) = true) :
    agree i (lowSet z) (highSet t) := by
  rcases ids z hz i yes with e | e | e | e | e | e | e | e | e | e | e
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).2.2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).2.2.2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp; exact (special t ht).2.2.2.2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp;
    exact (special t ht).2.2.2.2.2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp;
    exact (special t ht).2.2.2.2.2.2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp;
    exact (special t ht).2.2.2.2.2.2.2.2.2.1 size
  · rcases e with ⟨rfl, rfl⟩; apply (flagEq _ _ _).mp;
    exact (special t ht).2.2.2.2.2.2.2.2.2.2 size

private theorem coverL (l : Finset ℕ) (hl : l ⊆ lo) : ∃ x : Fin 512, lowSet x.val = l := by
  let idC (s : Finset ℕ) : ℕ := ∑ n ∈ s, 2 ^ (n - 1)
  have each : ∀ s ∈ lo.powerset, idC s < 512 ∧ lowSet (idC s) = s := by decide +kernel
  have h := each l (Finset.mem_powerset.mpr hl); exact ⟨⟨idC l, h.1⟩, h.2⟩

private theorem coverH (u : Finset ℕ) (hu : u ⊆ hi) : ∃ x : Fin 512, highSet x.val = u := by
  let idC (s : Finset ℕ) : ℕ := ∑ n ∈ s, 2 ^ (n - 10)
  have each : ∀ s ∈ hi.powerset, idC s < 512 ∧ highSet (idC s) = s := by decide +kernel
  have h := each u (Finset.mem_powerset.mpr hu); exact ⟨⟨idC u, h.1⟩, h.2⟩

-- The certificate works with the integer encoding `num l u`, `den l u` of the quotient, where
-- `l` and `u` are the parts of the support in `[1, 9]` and `[10, 18]`; the lemmas below identify
-- it with the rational quotient of the public statement.
private theorem encoded (i : Fin 4) (l u : Finset ℕ) (hl : l ⊆ lo) (hu : u ⊆ hi)
    (size : l.card + u.card = 4 + i.val) : agree i l u := by
  obtain ⟨x, rfl⟩ := coverL l hl; obtain ⟨y, rfl⟩ := coverH u hu
  by_cases h : exc i (lowSet x) = true
  · exact heavy x (by omega) i y (by omega) size h
  · exact light x (by omega) i (highSet y) hu size (Bool.eq_false_iff.mpr h)

private theorem wScale : ∀ n ∈ Finset.Icc (1 : ℕ) 18, (n : ℤ) * w n = 12252240 := by
  decide +kernel

private theorem wQ (n : ℕ) (hn : n ∈ Finset.Icc 1 18) : (w n : ℚ) = 12252240 / n := by
  have h : ((n : ℤ) : ℚ) * (w n : ℚ) = 12252240 := by exact_mod_cast wScale n hn
  have hn0 : (n : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
  rw [eq_div_iff hn0]; push_cast at h; linarith

private theorem cardSplit (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 18) (n : ℕ) (hn : n ∈ S) :
    ((S.filter (· ∣ n)).card : ℤ) = c (S.filter (· ≤ 9)) n + if n ≤ 9 then 0 else 1 := by
  have h1 := (Finset.card_filter_add_card_filter_not (s := S.filter (· ∣ n))
    (fun m ↦ m ≤ 9)).symm
  have h2 : (S.filter (· ∣ n)).filter (fun m ↦ m ≤ 9) = (S.filter (· ≤ 9)).filter (· ∣ n) := by
    ext m; simp only [Finset.mem_filter]; tauto
  have hn' := Finset.mem_Icc.mp (hS hn)
  have h3 : ((S.filter (· ∣ n)).filter (fun m ↦ ¬ m ≤ 9)).card = if n ≤ 9 then 0 else 1 := by
    split_ifs with h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm; rw [Finset.mem_filter] at hm
      have := Nat.le_of_dvd (by omega) hm.2; omega
    · rw [Finset.card_eq_one]; refine ⟨n, ?_⟩; ext m
      simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
      · rintro ⟨⟨hmS, k, hk⟩, hm9⟩
        have hm := Finset.mem_Icc.mp (hS hmS)
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
      · rintro rfl; exact ⟨⟨hn, dvd_refl _⟩, h⟩
  unfold c; rw [h1, h2, h3]; push_cast; ring

private theorem numQ (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 18) :
    (num (S.filter (· ≤ 9)) (S.filter (fun n ↦ ¬ n ≤ 9)) : ℚ) =
      12252240 * ∑ n ∈ S, ((S.filter (· ∣ n)).card : ℚ) / n := by
  have h : num (S.filter (· ≤ 9)) (S.filter (fun n ↦ ¬ n ≤ 9)) =
      ∑ n ∈ S, w n * ((S.filter (· ∣ n)).card : ℤ) := by
    unfold num
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n ↦ n ≤ 9)
      (fun n ↦ w n * ((S.filter (· ∣ n)).card : ℤ))]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_filter] at hn; rw [cardSplit S hS n hn.1]; simp only [hn.2, ↓reduceIte]; ring
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_filter] at hn; rw [cardSplit S hS n hn.1]; simp only [hn.2, ↓reduceIte]; ring
  rw [h]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [wQ n (hS hn)]; ring

private theorem denQ (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 18) :
    (den (S.filter (· ≤ 9)) (S.filter (fun n ↦ ¬ n ≤ 9)) : ℚ) =
      12252240 * ∑ n ∈ S, (1 : ℚ) / n := by
  unfold den; rw [Finset.sum_filter_add_sum_filter_not]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [wQ n (hS hn)]; ring

/-- **Determine sharp diagonal resonance ratios on supports through eighteen**

For a nonempty subset $S$ of $\{1,\ldots,18\}$, let $d_S(n)$ be the number of $m\in S$ dividing $n$,
and let $R(S)=\bigl(\sum_{n\in S}d_S(n)/n\bigr)\big/\sum_{n\in S}1/n$; the numerator is
$\sum_{m,n\in S,\,m\mid n}1/n$. For $k=4,5,6,7$ let the top values be
$26/15,57/31,55/28,122/59$ and the next values $39/23,90/49,100/51,43/21$; the next value
is smaller than the top value at each size.

Let the maximizers be $\{1,2,4,8\}$ and $\{2,4,8,16\}$ at size four, and
$\{1,2,4,8,16\}$, $\{1,2,3,4,6,12\}$ and $\{1,2,3,4,6,8,12\}$ at sizes five, six and seven.
Let the runners-up be $\{1,2,4,6\}$, $\{2,4,8,12\}$ and $\{3,6,12,18\}$ at size four,
$\{1,2,4,6,8\}$ and $\{2,4,8,12,16\}$ at size five, and $\{1,2,4,6,8,12\}$ and
$\{1,2,4,6,8,12,16\}$ at sizes six and seven. Each of these sets is contained in
$\{1,\ldots,18\}$ and has the size it is given for.

Then for each $k\in\{4,5,6,7\}$ and every $S\subseteq\{1,\ldots,18\}$ with $k$ elements:
if $S$ is a maximizer of size $k$, then $R(S)$ is the top value for $k$; if $S$ is a
runner-up of size $k$, then $R(S)$ is the next value for $k$; otherwise $R(S)$ is smaller
than the next value for $k$.

Source: Kannan Soundararajan, [*The distribution of values of zeta and L-functions*](https://arxiv.org/pdf/2112.03389#page=36)
§7, pp. 34–36, (7.3)–(7.4) and the diagonal $n=mk$ in the expansion after (7.13),
arXiv:2112.03389v1, 6 December 2021: for $r(n)=1/\sqrt n$ on $S$ and $T\ge 18$, $R(S)$ is the
ratio of the diagonal terms of the two integrals in (7.13) ($n=mk$ in the second, $m=n$ in the
first). The resulting rational diagonal weights and the finite sharp bounds and runners-up are
derived
here. -/
public theorem sharp_diagonal_resonance_ratios_on_supports_through_eighteen :
    let R (S : Finset ℕ) : ℚ :=
      (∑ n ∈ S, ((S.filter (· ∣ n)).card : ℚ) / n) / ∑ n ∈ S, (1 : ℚ) / n
    let top : Fin 4 → ℚ := ![26 / 15, 57 / 31, 55 / 28, 122 / 59]
    let next : Fin 4 → ℚ := ![39 / 23, 90 / 49, 100 / 51, 43 / 21]
    let first (i : Fin 4) : List (Finset ℕ) :=
      ![([{ 1, 2, 4, 8 }, { 2, 4, 8, 16 }] : List (Finset ℕ)),
          ([{ 1, 2, 4, 8, 16 }] : List (Finset ℕ)),
          ([{ 1, 2, 3, 4, 6, 12 }] : List (Finset ℕ)),
          ([{ 1, 2, 3, 4, 6, 8, 12 }] : List (Finset ℕ))]
        i
    let second (i : Fin 4) : List (Finset ℕ) :=
      ![([{ 1, 2, 4, 6 }, { 2, 4, 8, 12 }, { 3, 6, 12, 18 }] : List (Finset ℕ)),
          ([{ 1, 2, 4, 6, 8 }, { 2, 4, 8, 12, 16 }] : List (Finset ℕ)),
          ([{ 1, 2, 4, 6, 8, 12 }] : List (Finset ℕ)),
          ([{ 1, 2, 4, 6, 8, 12, 16 }] : List (Finset ℕ))]
        i
    (∀ i : Fin 4,
        next i < top i ∧
          (first i).length > 0 ∧
            (second i).length > 0 ∧
              (∀ s ∈ first i ++ second i, s ⊆ Finset.Icc 1 18 ∧ s.card = 4 + i.val)) ∧
      ∀ (i : Fin 4) (S : Finset ℕ), S ⊆ Finset.Icc 1 18 → S.card = 4 + i.val →
        if S ∈ first i then R S = top i
        else if S ∈ second i then R S = next i else R S < next i := by
  intro R top next fst snd
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [next, top]
  · revert i; decide +kernel
  intro i S hS hcard
  have hl : S.filter (· ≤ 9) ⊆ lo := fun n hn ↦ by
    rw [Finset.mem_filter] at hn; have := Finset.mem_Icc.mp (hS hn.1)
    exact Finset.mem_Icc.mpr ⟨this.1, hn.2⟩
  have hu : S.filter (fun n ↦ ¬ n ≤ 9) ⊆ hi := fun n hn ↦ by
    rw [Finset.mem_filter] at hn; have := Finset.mem_Icc.mp (hS hn.1)
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsize : (S.filter (· ≤ 9)).card + (S.filter (fun n ↦ ¬ n ≤ 9)).card = 4 + i.val := by
    rw [Finset.card_filter_add_card_filter_not]; exact hcard
  have key := encoded i _ _ hl hu hsize
  unfold agree at key; rw [Finset.filter_union_filter_not_eq] at key
  have hD : 0 < ∑ n ∈ S, (1 : ℚ) / n := by
    refine Finset.sum_pos (fun n hn ↦ ?_) (Finset.card_pos.mp (by omega))
    have := (Finset.mem_Icc.mp (hS hn)).1; positivity
  have hR : R S = (num (S.filter (· ≤ 9)) (S.filter (fun n ↦ ¬ n ≤ 9)) : ℚ) /
      den (S.filter (· ≤ 9)) (S.filter (fun n ↦ ¬ n ≤ 9)) := by
    rw [numQ S hS, denQ S hS, mul_div_mul_left _ _ (by norm_num)]
  have hden : (0 : ℚ) < den (S.filter (· ≤ 9)) (S.filter (fun n ↦ ¬ n ≤ 9)) := by
    rw [denQ S hS]; positivity
  have hab : top i = (a i : ℚ) / b i ∧ next i = (a2 i : ℚ) / b2 i ∧ (0 : ℚ) < b i ∧
      (0 : ℚ) < b2 i := by
    fin_cases i <;> norm_num [a, b, a2, b2, top, next]
  obtain ⟨ht, hn, hb, hb2⟩ := hab
  change if S ∈ first i then R S = top i
    else if S ∈ second i then R S = next i else R S < next i
  split_ifs at key ⊢
  · rw [hR, ht, div_eq_div_iff hden.ne' hb.ne']
    have := congrArg (Int.cast : ℤ → ℚ) key; push_cast at this; linarith
  · rw [hR, hn, div_eq_div_iff hden.ne' hb2.ne']
    have := congrArg (Int.cast : ℤ → ℚ) key; push_cast at this; linarith
  · rw [hR, hn, div_lt_div_iff₀ hden hb2]
    have := (Int.cast_lt (R := ℚ)).mpr key; push_cast at this; linarith

end MetaMathlibExt
