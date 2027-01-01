/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coercivity of the shifted injection form

The input maps take paths to their volume, derivative and boundary coordinates. Only the
diagonal diffusion has a sign. Choose a small trace radius before choosing the shift,
so that the gradient controls the feedback between components zero and three.
-/

open Set
open scoped RealInnerProductSpace

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

variable {n : ℕ} {X Q S : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

omit [CompleteSpace Q] in
private theorem coupling (M : Q →L[ℝ] Q) (x : Fin 4 → Q) (i j : Fin 4) :
    ⟪M (x j), x i⟫ ≤ ‖M‖ * ∑ k, ‖x k‖ ^ 2 := by
  apply (real_inner_le_norm _ _).trans
  refine (mul_le_mul_of_nonneg_right (M.le_opNorm _) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  have h (l : Fin 4) : ‖x l‖ ^ 2 ≤ ∑ k, ‖x k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
  exact mul_le_mul_of_nonneg_left (by nlinarith [h i, h j, sq_nonneg (‖x i‖ - ‖x j‖)])
    (norm_nonneg _)

private theorem absorb {a C δ B : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ) (hB : 0 ≤ B)
    (M : ℝ) : ∃ l : ℝ, ∀ v d s : ℝ, 0 ≤ d → (∀ r ∈ Ioc 0 a, r * s ≤ C * (v + r ^ 2 * d)) →
      δ / 2 * (v + d + s) ≤ δ * d - M * v + l * v - B * s := by
  let k := (B + δ / 2) * C
  have hk : 0 ≤ k := by unfold k; positivity
  let r := min a ((δ / 2) / (k + 1))
  have hr : 0 < r := by unfold r; positivity
  have hkr : k * r ≤ δ / 2 := by
    have hl := (le_div_iff₀ (by positivity : 0 < k + 1)).mp
      (show r ≤ δ / 2 / (k + 1) from min_le_right _ _)
    linarith
  refine ⟨M + δ / 2 + k / r, fun v d s hd ht => ?_⟩
  have hh : (B + δ / 2) * s ≤ k / r * v + k * r * d := by
    apply le_of_mul_le_mul_left _ hr
    have hh := mul_le_mul_of_nonneg_left (ht r ⟨hr, min_le_left _ _⟩)
      (show 0 ≤ B + δ / 2 by positivity)
    calc
      _ = (B + δ / 2) * (r * s) := by ring
      _ ≤ _ := hh
      _ = _ := by unfold k; field_simp
  linarith [mul_le_mul_of_nonneg_right hkr hd]

/-- With four value and boundary maps and `n` derivative maps per component between real
Hilbert spaces, suppose the squared coordinate norms sum to the squared path norm and the
boundary sum obeys the trace bound for `0 < r ≤ a` with `a > 0` and `C ≥ 0`. For diffusion operators
bounded below in quadratic form by `δ > 0`, any reaction matrix of bounded operators and
any bounded boundary feedback from component zero to three, some real shift `l` makes the
displayed form coercive with constant `δ / 2`. -/
public theorem shifted_form (U : Fin 4 → X →L[ℝ] Q) (D : Fin 4 → Fin n → X →L[ℝ] Q)
    (Z : Fin 4 → X →L[ℝ] S) (A : Fin 4 → Q →L[ℝ] Q) (R : Fin 4 → Fin 4 → Q →L[ℝ] Q)
    (B : S →L[ℝ] S) {a C δ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hA : ∀ i y, δ * ‖y‖ ^ 2 ≤ ⟪A i y, y⟫)
    (hn : ∀ x, ‖x‖ ^ 2 = (∑ i, ‖U i x‖ ^ 2) + (∑ i, ∑ k, ‖D i k x‖ ^ 2) + ∑ i, ‖Z i x‖ ^ 2)
    (ht : ∀ x r, r ∈ Ioc 0 a → r * (∑ i, ‖Z i x‖ ^ 2) ≤ C *
      ((∑ i, ‖U i x‖ ^ 2) + r ^ 2 * ∑ i, ∑ k, ‖D i k x‖ ^ 2)) :
    ∃ (l : ℝ) (L : X →L[ℝ] X), (∀ x, δ / 2 * ‖x‖ ^ 2 ≤ ⟪L x, x⟫) ∧
      ∀ x y, ⟪L x, y⟫ = (∑ i, ((∑ k, ⟪A i (D i k x), D i k y⟫) -
        (∑ j, ⟪R i j (U j x), U i y⟫) + l * ⟪U i x, U i y⟫)) - ⟪B (Z 0 x), Z 3 y⟫ := by
  let M := ∑ i, ∑ j, ‖R i j‖
  obtain ⟨l, hl⟩ := absorb ha hC hδ (norm_nonneg B) M
  let L := (∑ i, ((∑ k, (D i k).adjoint.comp ((A i).comp (D i k))) -
    (∑ j, (U i).adjoint.comp ((R i j).comp (U j))) + l • (U i).adjoint.comp (U i))) -
    (Z 3).adjoint.comp (B.comp (Z 0))
  have he (x y : X) : ⟪L x, y⟫ = (∑ i, ((∑ k, ⟪A i (D i k x), D i k y⟫) -
      (∑ j, ⟪R i j (U j x), U i y⟫) + l * ⟪U i x, U i y⟫)) - ⟪B (Z 0 x), Z 3 y⟫ := by
    simp only [L, sub_apply, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, sum_inner, inner_sub_left, inner_add_left,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨l, L, fun x => ?_, he⟩
  rw [he, hn]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, real_inner_self_eq_norm_sq,
    ← Finset.mul_sum]
  apply (hl _ _ _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (ht x)).trans
  refine sub_le_sub (add_le_add (sub_le_sub ?_ ?_) le_rfl) (coupling B (fun i => Z i x) 3 0)
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hA _ _
  · simp only [M, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => coupling _ (fun k => U k x) i j

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
