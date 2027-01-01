/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import MathlibExt.GraphTheory.HamiltonCyclePacking.LocalLemma
import Mathlib.Tactic

/-!
# Pivots that meet all sets of a locally sparse family well
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/- The number of sets of a family that meet a given set. -/
private theorem card_not_disjoint_le {V ι : Type*} [DecidableEq V] [Fintype ι] (T : ι → Finset V)
    {m : ℕ}
    (hm : ∀ p, #{j | p ∈ T j} ≤ m) (N : Finset V) [DecidablePred fun j => ¬ Disjoint N (T j)] :
    #{j | ¬ Disjoint N (T j)} ≤ #N * m := by
  classical
  have h : ({j | ¬ Disjoint N (T j)} : Finset ι) ⊆ N.biUnion fun p => {j | p ∈ T j} := by
    intro j hj
    obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, hp'⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun p _ => hm p).trans ?_
  rw [sum_const, smul_eq_mul]

/- The expected exponential of the number of selected elements of a set of at most three. -/
private theorem ex_exp_three_le {V : Type*} [DecidableEq V] {E N : Finset V} {θ t : ℝ} (h0 : 0 ≤ θ)
    (ht : 0 ≤ t) (hN : #N ≤ 3) :
    ex E θ (fun S => Real.exp (t * #(S ∩ N))) ≤ Real.exp (3 * θ * Real.exp t) := by
  rw [ex_exp_card]
  have h3 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  have h4 : 1 + θ * (Real.exp t - 1) ≤ Real.exp (θ * Real.exp t) := by
    have h5 := Real.add_one_le_exp (θ * Real.exp t)
    linarith
  have h7 : #(E ∩ N) ≤ 3 := (card_le_card inter_subset_right).trans hN
  have h8 : 1 ≤ 1 + θ * (Real.exp t - 1) := by have := mul_nonneg h0 h3; linarith
  calc (1 + θ * (Real.exp t - 1)) ^ #(E ∩ N) ≤ (1 + θ * (Real.exp t - 1)) ^ 3 :=
        pow_le_pow_right₀ h8 h7
    _ ≤ Real.exp (θ * Real.exp t) ^ 3 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

open Classical in
/-- Under the local size, incidence and weight bounds a pivot set meets each lower set in at least
`1 - ε` times its target and each upper set in at most `(1 + ε) θ M` vertices while respecting the
exponential load bound. -/
theorem exists_step_set_local {V ι₁ ι₂ : Type*} [Fintype V] [DecidableEq V] [Fintype ι₁]
    [Fintype ι₂] {θ M c t ε : ℝ} {r m : ℕ} (ht : 0 ≤ t) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hM0 : 0 < M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (Lo : ι₁ → Finset V) (Hi : ι₂ → Finset V) (hLo : ∀ i, 4 * c ≤ ε ^ 2 * (θ * #(Lo i)))
    (hLo0 : ∀ i, 0 < #(Lo i)) (hHi : ∀ i, (#(Hi i) : ℝ) ≤ M) (hMc : 4 * c ≤ ε ^ 2 * (θ * M))
    (hLor : ∀ i, #(Lo i) ≤ r) (hHir : ∀ i, #(Hi i) ≤ r)
    (hm : ∀ p, #{i | p ∈ Lo i} + #{i | p ∈ Hi i} ≤ m)
    (hc : 8 * ((r : ℝ) * m + 1) * Real.exp (-c) ≤ 1) (N : V → Finset V) (hN : ∀ v, #(N v) ≤ 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Finset V, (∀ i, (1 - ε) * (θ * #(Lo i)) ≤ #(S ∩ Lo i)) ∧
      (∀ i, (#(S ∩ Hi i) : ℝ) ≤ (1 + ε) * (θ * M)) ∧
      (1 - 12 * m * Real.exp (-c)) * ∑ v, w v * Real.exp (t * #(S ∩ N v)) ≤
        Real.exp (3 * θ * Real.exp t) * ∑ v, w v := by
  let T : ι₁ ⊕ ι₂ → Finset V := Sum.elim Lo Hi
  let B : ι₁ ⊕ ι₂ → Finset V → Prop := Sum.elim
    (fun i S => (#(S ∩ Lo i) : ℝ) < (1 - ε) * (θ * #(Lo i)))
    fun i S => (1 + ε) * (θ * M) < #(S ∩ Hi i)
  have he0 := Real.exp_pos (-c)
  set x := 4 * Real.exp (-c) with hx
  have hx0 : 0 < x := by positivity
  have hrm : (0 : ℝ) ≤ (r : ℝ) * m := by positivity
  have hxD : (r * m : ℕ) * x ≤ 1 / 2 := by
    push_cast
    have : (r : ℝ) * m * Real.exp (-c) ≤ (r * m + 1) * Real.exp (-c) := by gcongr; linarith
    rw [hx]; linarith
  have hx1 : x ≤ 1 / 2 := by
    have : 1 * Real.exp (-c) ≤ (r * m + 1) * Real.exp (-c) := by gcongr; linarith
    rw [hx]; linarith
  have hmT : ∀ p, #{j | p ∈ T j} ≤ m := by
    intro p
    refine le_trans (le_of_eq ?_) (hm p)
    rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]
    simp only [T, Sum.elim_inl, Sum.elim_inr]
    congr!
  have hTr : ∀ j, #(T j) ≤ r := by
    rintro (i | i)
    · exact hLor i
    · exact hHir i
  have hbern : ∀ D : ℕ, 1 - D * x ≤ (1 - x) ^ D := by
    intro D
    have h1 := one_add_mul_le_pow (a := -x) (by linarith) D
    have h2 : 1 + (D : ℝ) * -x = 1 - D * x := by ring
    rw [h2] at h1
    exact h1
  have hhalf : 1 / 2 ≤ (1 - x) ^ (r * m) := by
    have := hbern (r * m)
    linarith
  have hprob : ∀ j, pr (univ : Finset V) θ (B j) ≤ x * (1 - x) ^ (r * m) := by
    have h1 : 2 * Real.exp (-c) ≤ x * (1 - x) ^ (r * m) := by
      calc 2 * Real.exp (-c) = x * (1 / 2) := by rw [hx]; ring
        _ ≤ _ := by gcongr
    rintro (i | i)
    · refine le_trans ?_ h1
      have h2 : (0 : ℝ) < #(Lo i) := by exact_mod_cast hLo0 i
      have h3 : 0 < θ * #(Lo i) := by positivity
      have h5 : ε * (θ * #(Lo i)) ≤ 1 * (θ * #(Lo i)) := by gcongr
      refine (pr_mono hθ0.le hθ1 (B := fun S => ε * (θ * #(Lo i)) ≤
        |(#(S ∩ Lo i) : ℝ) - θ * #(Lo i)|) fun S _ h => ?_).trans
        ((pr_card_deviation (subset_univ _) hθ0.le hθ1 h3 le_rfl (by positivity)
          (by linarith)).trans ?_)
      · simp only [B, Sum.elim_inl] at h
        exact le_abs.mpr (.inr (by linarith))
      · have h4 : (ε * (θ * #(Lo i))) ^ 2 / (4 * (θ * #(Lo i))) = ε ^ 2 * (θ * #(Lo i)) / 4 := by
          field_simp
        rw [h4]
        gcongr
        linarith [hLo i]
    · refine le_trans ?_ h1
      have h3 : 0 < θ * M := by positivity
      have h5 : θ * #(Hi i) ≤ θ * M := by gcongr; exact hHi i
      have h6 : ε * (θ * M) ≤ 1 * (θ * M) := by gcongr
      refine (pr_mono hθ0.le hθ1 (B := fun S => ε * (θ * M) ≤
        |(#(S ∩ Hi i) : ℝ) - θ * #(Hi i)|) fun S _ h => ?_).trans
        ((pr_card_deviation (subset_univ _) hθ0.le hθ1 h3 h5 (by positivity)
          (by linarith)).trans ?_)
      · simp only [B, Sum.elim_inr] at h
        exact le_abs.mpr (.inl (by linarith))
      · have h4 : (ε * (θ * M)) ^ 2 / (4 * (θ * M)) = ε ^ 2 * (θ * M) / 4 := by field_simp
        rw [h4]
        gcongr
        linarith
  obtain ⟨S, -, h1, h2⟩ := exists_local_choice (E := (univ : Finset V)) (ρ := θ) (x := x) hθ0.le
    hθ1 hx0.le (by linarith) T B (by
      rintro (i | i) S
      · simp only [B, T, Sum.elim_inl, inter_assoc, inter_self]
      · simp only [B, T, Sum.elim_inr, inter_assoc, inter_self])
    (D := r * m) (D' := 3 * m) (fun j => (card_not_disjoint_le T hmT (T j)).trans
      (Nat.mul_le_mul_right _ (hTr j))) hprob N
    (fun v => (card_not_disjoint_le T hmT (N v)).trans (Nat.mul_le_mul_right _ (hN v)))
    (fun v S => w v * Real.exp (t * #(S ∩ N v)))
    (fun v S => mul_nonneg (hw v) (Real.exp_pos _).le)
    (fun v S => by simp only [inter_assoc, inter_self])
  refine ⟨S, fun i => not_lt.mp (h1 (.inl i)), fun i => not_lt.mp (h1 (.inr i)), ?_⟩
  have h3 : ∑ v, ex (univ : Finset V) θ (fun S => w v * Real.exp (t * #(S ∩ N v))) ≤
      Real.exp (3 * θ * Real.exp t) * ∑ v, w v := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [ex_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ex_exp_three_le hθ0.le ht (hN v)) (hw v)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h2.trans h3)
  · refine le_trans (le_of_eq ?_) (hbern (3 * m))
    rw [hx]; push_cast; ring
  · exact sum_nonneg fun v _ => mul_nonneg (hw v) (Real.exp_pos _).le

end MathlibExt.GraphTheory.HamiltonCyclePacking
