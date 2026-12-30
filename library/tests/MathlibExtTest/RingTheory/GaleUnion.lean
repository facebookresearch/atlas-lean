/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.GaleUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A five-row reduced Gale diagram with a repeated direction -/

open Matrix Real GaleUnion

private def A : Matrix (Fin 3) (Fin 5) ℤ :=
  !![1, 0, 0, 1, 0; 0, 1, 0, 1, 0; 0, 0, 1, 0, 1]

private def B : Matrix (Fin 5) (Fin 2) ℤ := !![0, -1; 0, -1; 1, 0; 0, 1; -1, 0]

private lemma kernel {z : Fin 5 → ℤ} (hz : A *ᵥ z = 0) :
    z 0 + z 3 = 0 ∧ z 1 + z 3 = 0 ∧ z 2 + z 4 = 0 := by
  simpa [A, mulVec, dotProduct, Fin.sum_univ_succ] using
    And.intro (congrFun hz 0) (And.intro (congrFun hz 1) (congrFun hz 2))

private def data : Data 5 where
  hn := by decide
  A := A
  rank := by
    refine (Matrix.mulVec_surjective_iff_rank_eq_card.mp ?_).trans (Fintype.card_fin _)
    intro y
    refine ⟨![y 0, y 1, y 2, 0, 0], ?_⟩
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_succ]
  B := B
  basis := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := kernel hz
    refine ⟨![z 2, z 3], ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two] <;> omega
    · intro c hc
      have h := And.intro (congrFun hc 2) (congrFun hc 3)
      simp [B, mulVec, dotProduct, Fin.sum_univ_two] at h
      ext i
      fin_cases i <;> simp [h.1, h.2]
  rows := by
    intro i hi
    have h := And.intro (congrFun hi 0) (congrFun hi 1)
    fin_cases i <;> norm_num [B] at h
  pointed := by
    intro z hz hp
    obtain ⟨h0, h1, h2⟩ := kernel hz
    have nonneg : 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ 0 ≤ z 4 :=
      ⟨hp 0, hp 1, hp 2, hp 3, hp 4⟩
    ext i
    fin_cases i <;> simp <;> omega
  order := 1

private lemma rays (i : Fin 5) :
    ray data i = ![(1, 0), (1, 0), (0, 1), (-1, 0), (0, -1)] i := by
  fin_cases i <;> rfl

private noncomputable def ordering : GaleUnion.Ordering data where
  θ := ![0, 0, π / 2, π, π + π / 2]
  angle := by
    intro i
    refine ⟨1, one_pos, ?_⟩
    rw [rays]
    fin_cases i <;> norm_num [sin_add_pi_div_two, cos_add_pi_div_two]
  gap := by
    intro i
    rw [Set.mem_Ico]
    constructor <;> fin_cases i <;> norm_num <;> linarith [pi_pos]

/-- The first two rows are tied and the last cone returns to the first row. -/
example : ray data 0 = ray data 1 ∧ (finRotate 5 4).val = 0 :=
  ⟨rfl, (rules data ordering).1 4 rfl⟩

-- The first and third quadrants have a primitive horizontal generator of sign a.
private lemma axis_mem (i : Fin 5) (a : ℤ) (ha : a = 1 ∨ a = -1)
    (h₁ : ray data i = (a, 0)) (h₂ : ray data (finRotate 5 i) = (0, a)) :
    (a, 0) ∈ localSet ordering i := by
  have gen := ((rules data ordering).2.1 i).1
  rw [Set.mem_ofPred_eq, h₁, h₂] at gen
  have start : (a, 0) ∈ (AddSubmonoid.closure (localSet ordering i) : Set (ℤ × ℤ)) := by
    rw [gen]
    exact ⟨1, 0, one_pos.le, le_rfl, by simp⟩
  have quadrant (x : ℤ × ℤ) (hx : x ∈ AddSubmonoid.closure (localSet ordering i)) :
      0 ≤ a * x.1 ∧ 0 ≤ a * x.2 := by
    change x ∈ (AddSubmonoid.closure (localSet ordering i) : Set (ℤ × ℤ)) at hx
    rw [gen] at hx
    obtain ⟨s, t, hs, ht, he⟩ := hx
    simp only [Prod.mk.injEq, Int.cast_zero, mul_zero, add_zero, zero_add] at he
    have sq : (a : ℝ) * a = 1 := by rcases ha with rfl | rfl <;> norm_num
    have h : 0 ≤ (a : ℝ) * x.1 ∧ 0 ≤ (a : ℝ) * x.2 := by
      rw [he.1, he.2, mul_left_comm (a : ℝ) s, mul_left_comm (a : ℝ) t, sq, mul_one, mul_one]
      exact ⟨hs, ht⟩
    exact_mod_cast h
  suffices ∀ u ∈ AddSubmonoid.closure (localSet ordering i), u = (a, 0) →
      u ∈ localSet ordering i from this _ start rfl
  intro u hu
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx => exact fun _ => hx
  | zero => rcases ha with rfl | rfl <;> simp [Prod.ext_iff]
  | add x y hx hy ihx ihy =>
    intro he
    have qx := quadrant x hx
    have qy := quadrant y hy
    have split : x = 0 ∨ y = 0 := by
      rcases ha with rfl | rfl <;> simp [Prod.ext_iff] at qx qy he ⊢ <;> omega
    rcases split with rfl | rfl
    · simpa using ihy (by simpa using he)
    · simpa using ihx (by simpa using he)

/-- The two horizontal unit vectors occur in distinct cones and both survive the sign test. -/
example : (1, 0) ∈ basisSet ordering ∧ (-1, 0) ∈ basisSet ordering := by
  obtain ⟨_, _, mem, symm⟩ := rules data ordering
  have h := (mem (1, 0)).mpr ⟨1, 3, axis_mem 1 1 (.inl rfl) rfl rfl,
    axis_mem 3 (-1) (.inr rfl) rfl rfl⟩
  exact ⟨h, (symm _).mpr h⟩
