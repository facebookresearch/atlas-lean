/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate reflection symmetry from finitely many Fourier modes

For any continuous function on the unit circle, small nonconstant Fourier
sums of a finite sample make the sums of the function on the sample and on
its reflection close. Only a fixed finite set of modes needs to be tested.
-/

public section

open Finset AddCircle
open scoped ComplexConjugate

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma reflected_mode (n : ℤ) (c x : AddCircle (1 : ℝ)) :
    fourier n (c - x) = fourier n c * conj (fourier n x) := by
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, toCircle_add, toCircle_neg,
    Circle.coe_mul, Circle.coe_inv_eq_conj]

private def Controlled (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ I : Finset ℤ, ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : Finset ℕ) (x : ℕ → AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)),
    (∀ n ∈ I, n ≠ 0 → ‖∑ i ∈ S, fourier n (x i)‖ ≤ δ * S.card) →
    ‖∑ i ∈ S, (f (x i) - f (c - x i))‖ ≤ ε * S.card

private lemma controlled_mode (n : ℤ) : Controlled (fourier n) := by
  intro ε hε
  refine ⟨{n}, ε / 2, by positivity, ?_⟩
  intro S x c h
  by_cases hn : n = 0
  · simp only [hn, fourier_zero, sub_self, sum_const_zero, norm_zero]
    positivity
  have hb := h n (mem_singleton_self n) hn
  simp only [reflected_mode, sum_sub_distrib, ← mul_sum, ← map_sum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖fourier n c‖ = 1 from Circle.norm_coe _, Complex.norm_conj]
  linarith

private lemma controlled_span {f : C(AddCircle (1 : ℝ), ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (@fourier 1))) : Controlled f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n, rfl⟩ := h
    exact controlled_mode n
  | zero =>
    intro ε hε
    refine ⟨∅, 1, zero_lt_one, ?_⟩
    intro S x c _
    simp only [ContinuousMap.zero_apply, sub_self, sum_const_zero, norm_zero]
    positivity
  | add f g _ _ ih jh =>
    intro ε hε
    obtain ⟨I, δ, hδ, hi⟩ := ih (ε / 2) (by positivity)
    obtain ⟨J, γ, hγ, hj⟩ := jh (ε / 2) (by positivity)
    refine ⟨I ∪ J, min δ γ, by positivity, ?_⟩
    intro S x c h
    have he := hi S x c (fun n hn hn' =>
      (h _ (mem_union_left _ hn) hn').trans (by gcongr; exact min_le_left _ _))
    have he' := hj S x c (fun n hn hn' =>
      (h _ (mem_union_right _ hn) hn').trans (by gcongr; exact min_le_right _ _))
    simp only [ContinuousMap.add_apply, add_sub_add_comm, sum_add_distrib]
    exact (norm_add_le _ _).trans ((add_le_add he he').trans (by linarith))
  | smul a f _ ih =>
    intro ε hε
    obtain ⟨I, δ, hδ, hi⟩ := ih (ε / (‖a‖ + 1)) (by positivity)
    refine ⟨I, δ, hδ, ?_⟩
    intro S x c h
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, ← mul_sum, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hi S x c h) (norm_nonneg a)).trans ?_
    rw [← mul_assoc]
    have : ‖a‖ * (ε / (‖a‖ + 1)) ≤ ε := by field_simp; linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)

/-- Given a continuous complex function on the unit circle and `ε > 0`,
there are finitely many frequencies and `δ > 0` such that for any sample
indexed by a finite set of naturals, if the Fourier sums at the indicated
nonzero frequencies have norm at most `δ` times the sample size, reflection
`x ↦ c - x` about any center changes the sum by at most `ε` times that size.
This uses `span_fourier_closure_eq_top`. -/
theorem fourier_reflection (f : C(AddCircle (1 : ℝ), ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset ℤ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : Finset ℕ) (x : ℕ → AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)),
      (∀ n ∈ I, n ≠ 0 → ‖∑ i ∈ S, fourier n (x i)‖ ≤ δ * S.card) →
      ‖∑ i ∈ S, (f (x i) - f (c - x i))‖ ≤ ε * S.card := by
  let V := Submodule.span ℂ (Set.range (@fourier 1))
  have hd : f ∈ closure (V : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    simp [V, span_fourier_closure_eq_top]
  obtain ⟨g, hg, he⟩ := Metric.mem_closure_iff.mp hd (ε / 4) (by positivity)
  obtain ⟨I, δ, hδ, hi⟩ := controlled_span hg (ε / 2) (by positivity)
  refine ⟨I, δ, hδ, ?_⟩
  intro S x c h
  have hw (t : AddCircle (1 : ℝ)) : ‖f t - g t‖ ≤ ε / 4 :=
    ((f - g).norm_coe_le_norm t).trans (by rw [← dist_eq_norm]; exact he.le)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (show _ ≤ ε / 2 * S.card from ?_)
    (hi S x c h)).trans ?_)
  · rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ => ε / 2) ?_).trans ?_
    · intro i _
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans ((add_le_add (hw _) (hw _)).trans (by linarith))
    · rw [sum_const, nsmul_eq_mul, mul_comm]
  · linarith

end MathlibExt.NumberTheory.SquarefreeBinomial
