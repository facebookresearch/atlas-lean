/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.StrangSecondLemma

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tests for Strang's second lemma

The concrete examples use `ℝ × ℝ` with its maximum norm, the continuous
embedding `x ↦ (2 * x, 0)`, the discrete embedding `y ↦ (0, y)`, the
bilinear form `a(v, w) = v.2 * w.2`, and the load `F(y) = 3 * y`.
For `u = 1` the best-approximation error is `2` and the consistency
supremum is `3`; the discrete solution is `3`. The continuous embedding
is not isometric, and the two embedded spaces are distinct.

## Main results

* `MathlibExtTest.Analysis.StrangSecondLemma.nonconforming_bound` applies
  `MathlibExt.Analysis.InnerProductSpace.StrangLemma.strang_second_lemma`
  to every solution of this concrete discrete problem.
* `MathlibExtTest.Analysis.StrangSecondLemma.consistent_error_bound`
  derives the best-approximation estimate when the consistency residual
  vanishes, with the same space, embedding, boundedness, coercivity, and
  discrete-solution assumptions as the main theorem.
* `MathlibExtTest.Analysis.StrangSecondLemma.represented_solution`
  deduces exact reproduction when the continuous solution is represented
  in the discrete space under those assumptions and zero consistency.

See S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element
Methods*, 3rd ed., (10.1.1) Lemma, p. 272, which states this estimate when `H`
is a Hilbert space containing `V` and `Vh`; the statement here generalises it to
a normed space `H`. See also P. G. Ciarlet, *The Finite Element Method for
Elliptic Problems*, Theorem 4.2.2.
-/

namespace MathlibExtTest.Analysis.StrangSecondLemma

open MathlibExt.Analysis.InnerProductSpace.StrangLemma

private noncomputable def embedding : ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.inl ℝ ℝ ℝ).comp (2 • LinearMap.id)

private theorem embedding_apply (x : ℝ) : embedding x = (2 * x, 0) := by
  simp [embedding]

private theorem embedding_injective : Function.Injective embedding := by
  intro x y h
  have hfst := congrArg Prod.fst h
  simp only [embedding_apply] at hfst
  linarith

private noncomputable def form : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem form_apply (v w : ℝ × ℝ) : form v w = v.2 * w.2 := by
  simp [form, ContinuousLinearMap.bilinearComp_apply]

private noncomputable def load : ℝ →L[ℝ] ℝ :=
  3 • ContinuousLinearMap.id ℝ ℝ

private theorem load_apply (w : ℝ) : load w = 3 * w := by
  simp [load]

private theorem form_bounded (v w : ℝ × ℝ) :
    ‖form v w‖ ≤ (1 : ℝ) * ‖v‖ * ‖w‖ := by
  rw [form_apply, norm_mul, one_mul]
  exact mul_le_mul (norm_snd_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _)

private theorem form_coercive (w : ℝ) :
    (1 : ℝ) * ‖LinearIsometry.inr ℝ ℝ ℝ w‖ * ‖LinearIsometry.inr ℝ ℝ ℝ w‖
      ≤ form (LinearIsometry.inr ℝ ℝ ℝ w) (LinearIsometry.inr ℝ ℝ ℝ w) := by
  rw [(LinearIsometry.inr ℝ ℝ ℝ).norm_map]
  simp only [form_apply, LinearIsometry.inr_apply, Real.norm_eq_abs, one_mul]
  exact le_of_eq (abs_mul_abs_self w)

private theorem best_approximation :
    (⨅ vh : ℝ, ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ vh‖) = 2 := by
  apply le_antisymm
  · calc (⨅ vh : ℝ, ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ vh‖)
        ≤ ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ 0‖ :=
          ciInf_le ⟨0, by rintro _ ⟨vh, rfl⟩; exact norm_nonneg _⟩ 0
      _ = 2 := by norm_num [embedding_apply, LinearIsometry.inr_apply, Prod.norm_def]
  · refine le_ciInf fun vh => ?_
    calc (2 : ℝ) = ‖(embedding 1 - LinearIsometry.inr ℝ ℝ ℝ vh).1‖ := by
          norm_num [embedding_apply, LinearIsometry.inr_apply]
      _ ≤ ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ vh‖ := norm_fst_le _

private theorem residual_ratio (w : ℝ) (hw : w ≠ 0) :
    ‖form (embedding 1) (LinearIsometry.inr ℝ ℝ ℝ w) - load w‖
      / ‖LinearIsometry.inr ℝ ℝ ℝ w‖ = 3 := by
  rw [(LinearIsometry.inr ℝ ℝ ℝ).norm_map]
  simp only [form_apply, embedding_apply, LinearIsometry.inr_apply, zero_mul,
    load_apply, zero_sub, norm_neg, norm_mul]
  norm_num
  exact mul_div_cancel_right₀ 3 (norm_ne_zero_iff.mpr hw)

private theorem consistency_supremum :
    (⨆ (w : ℝ) (_ : w ≠ 0),
      ‖form (embedding 1) (LinearIsometry.inr ℝ ℝ ℝ w) - load w‖
        / ‖LinearIsometry.inr ℝ ℝ ℝ w‖) = 3 := by
  have hupper (w : ℝ) : (⨆ (_ : w ≠ 0),
      ‖form (embedding 1) (LinearIsometry.inr ℝ ℝ ℝ w) - load w‖
        / ‖LinearIsometry.inr ℝ ℝ ℝ w‖) ≤ 3 :=
    Real.iSup_le (fun hw => le_of_eq (residual_ratio w hw)) (by norm_num)
  apply le_antisymm
  · exact ciSup_le hupper
  · have hbdd : BddAbove (Set.range fun w : ℝ => ⨆ (_ : w ≠ 0),
        ‖form (embedding 1) (LinearIsometry.inr ℝ ℝ ℝ w) - load w‖
          / ‖LinearIsometry.inr ℝ ℝ ℝ w‖) := by
      refine ⟨3, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact hupper w
    have h := le_ciSup hbdd (1 : ℝ)
    rw [ciSup_pos (one_ne_zero : (1 : ℝ) ≠ 0), residual_ratio 1 one_ne_zero] at h
    exact h

private theorem nonconforming_bound (uh : ℝ)
    (huh : ∀ vh, form (LinearIsometry.inr ℝ ℝ ℝ uh)
      (LinearIsometry.inr ℝ ℝ ℝ vh) = load vh) :
    ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ uh‖ ≤ 7 := by
  have h := strang_second_lemma embedding embedding_injective
    (LinearIsometry.inr ℝ ℝ ℝ) form load (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) form_bounded form_coercive (u := 1) huh
  norm_num only [best_approximation, consistency_supremum] at h
  exact h

example : ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ 3‖ ≤ 7 := by
  apply nonconforming_bound
  intro vh
  simp [form_apply, LinearIsometry.inr_apply, load_apply]

example : ‖embedding 1 - LinearIsometry.inr ℝ ℝ ℝ 3‖ = 3 := by
  norm_num [embedding_apply, LinearIsometry.inr_apply, Prod.norm_def]

private theorem consistent_error_bound
    {V Vh H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Vh] [NormedSpace ℝ Vh] [FiniteDimensional ℝ Vh]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (JV : V →ₗ[ℝ] H) (hJV : Function.Injective JV) (Jh : Vh →ₗᵢ[ℝ] H)
    (ah : H →L[ℝ] H →L[ℝ] ℝ) (Fh : Vh →L[ℝ] ℝ)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hbound : ∀ v w, ‖ah v w‖ ≤ M * ‖v‖ * ‖w‖)
    (hco : ∀ vh : Vh, α * ‖Jh vh‖ * ‖Jh vh‖ ≤ ah (Jh vh) (Jh vh))
    {u : V} {uh : Vh} (huh : ∀ vh, ah (Jh uh) (Jh vh) = Fh vh)
    (hconsistent : ∀ wh, ah (JV u) (Jh wh) = Fh wh) :
    ‖JV u - Jh uh‖ ≤ (1 + M / α) * (⨅ vh : Vh, ‖JV u - Jh vh‖) := by
  simpa only [hconsistent, sub_self, norm_zero, zero_div, Real.iSup_const_zero,
    mul_zero, add_zero] using strang_second_lemma JV hJV Jh ah Fh hM hα hbound hco (u := u) huh

private theorem represented_solution
    {V Vh H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Vh] [NormedSpace ℝ Vh] [FiniteDimensional ℝ Vh]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (JV : V →ₗ[ℝ] H) (hJV : Function.Injective JV) (Jh : Vh →ₗᵢ[ℝ] H)
    (ah : H →L[ℝ] H →L[ℝ] ℝ) (Fh : Vh →L[ℝ] ℝ)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hbound : ∀ v w, ‖ah v w‖ ≤ M * ‖v‖ * ‖w‖)
    (hco : ∀ vh : Vh, α * ‖Jh vh‖ * ‖Jh vh‖ ≤ ah (Jh vh) (Jh vh))
    {u : V} {uh : Vh} (huh : ∀ vh, ah (Jh uh) (Jh vh) = Fh vh)
    (hconsistent : ∀ wh, ah (JV u) (Jh wh) = Fh wh)
    (vh : Vh) (hvh : JV u = Jh vh) : uh = vh := by
  have hbest : (⨅ wh : Vh, ‖JV u - Jh wh‖) ≤ 0 := by
    calc (⨅ wh : Vh, ‖JV u - Jh wh‖) ≤ ‖JV u - Jh vh‖ :=
          ciInf_le ⟨0, by rintro _ ⟨wh, rfl⟩; exact norm_nonneg _⟩ vh
      _ = 0 := by rw [hvh, sub_self, norm_zero]
  have h := consistent_error_bound JV hJV Jh ah Fh hM hα hbound hco huh hconsistent
  have hzero : ‖JV u - Jh uh‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    exact h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbest)
  apply Jh.injective
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm.trans hvh

end MathlibExtTest.Analysis.StrangSecondLemma
