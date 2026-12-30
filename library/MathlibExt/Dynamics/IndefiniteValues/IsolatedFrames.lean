/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.FlagReturns
public import MathlibExt.Dynamics.IndefiniteValues.NullCone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# An isolated form would force returns in a flag

Under the hypotheses of `not_isolated`, suppose the Gram matrix is isolated
in the hull. Nearby returns then give exact integral symmetries. For a
second form obtained by a rational-linear map, the values at `cone t` on
the null slice `z = 1` stay bounded along returns with `t` tending to
positive infinity. The second form therefore distinguishes the
last-coordinate plane, contradicting transverse recurrence.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private theorem flag_of_invariance {k B : M3} {a d : ℝ}
    (he : ∀ v : V3, quadForm B v = a * quadForm J v + d * (v 2) ^ 2) (hd : d ≠ 0)
    (hJ : gram k = J) (hb : pull B k = B) : Flag k := by
  have hw (v : V3) : (k.mulVec v 2) ^ 2 = v 2 ^ 2 := by
    have h := congrArg (fun m => quadForm m v) hb
    change quadForm (pull B k) v = quadForm B v at h
    rw [quadForm_congr, he, he, ← quadForm_congr J, ← pull, show pull J k = J from hJ] at h
    exact mul_left_cancel₀ hd (add_left_cancel h)
  have h1 := hw (Pi.single 0 1)
  have h2 := hw (Pi.single 1 1)
  exact ⟨by simpa using h1, by simpa using h2⟩

private theorem symmetry_return {y k γ B : M3} {t : ℝ} (hy : y.det ≠ 0) (hγ : Change γ)
    (he : k * y = shear t * y * γ) (hk : gram k = J)
    (hs : ∀ f : M3, Change f → pull (gram y) f = gram y → pull (pull B y) f = pull B y) :
    pull (pull B (shear (-t))) k = B := by
  have hrel : pull (gram y) γ = gram y := by
    have h : gram (k * y) = gram y := by
      rw [gram, pull_mul, show pull J k = J from hk]
      rfl
    rw [he, gram, pull_mul, pull_mul, J, pencil_shear] at h
    exact h
  have h : (shear (-t) * k) * y = y * γ := by
    rw [mul_assoc, he, ← mul_assoc, ← mul_assoc, ← shear_add, neg_add_cancel, shear_zero, one_mul]
  have hb : pull (pull (pull B (shear (-t))) k) y = pull B y := by
    rw [← pull_mul, ← pull_mul, ← mul_assoc, h, pull_mul, hs _ hγ hrel]
  exact (pull_cancel _ hy).symm.trans
    ((congrArg (fun m => pull m y⁻¹) hb).trans (pull_cancel _ hy))

private theorem large_cone {B : M3}
    (ht : Filter.Tendsto (fun t => |quadForm B (cone t)|) Filter.atTop Filter.atTop) :
    ∃ (U : Set M3) (T : ℝ), U ∈ nhds 1 ∧ ∀ k ∈ U, ∀ t ≥ T,
      pull (pull B (shear (-t))) k ≠ B := by
  let v : V3 := ![0,0,1]
  let f (k : M3) := |quadForm (pull B k⁻¹) v|
  have hc : ContinuousAt (Inv.inv : M3 → M3) 1 := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  have hf : ContinuousAt f 1 := by
    have h : Continuous (fun k => |quadForm (pull B k) v|) := by unfold quadForm pull; fun_prop
    exact h.continuousAt.comp hc
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (f 1 + 1))
  refine ⟨{k : M3 | f k < f 1 + 1 ∧ k.det ≠ 0}, T, ?_, ?_⟩
  · exact Filter.inter_mem (hf.tendsto.eventually_lt_const (by linarith))
      ((continuous_id.matrix_det.tendsto (1 : M3)).eventually_ne (by simp))
  rintro k ⟨hk, hd⟩ t ht' he
  have hv : (shear (-t)).mulVec v = cone t := by
    funext i
    fin_cases i <;> simp [shear, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cone]
  have h : |quadForm B (cone t)| = f k := by
    dsimp [f]
    rw [← hv, ← quadForm_congr, ← pull, ← pull_cancel (pull B (shear (-t))) hd, he]
  exact (hT t ht').not_ge (h.trans_le hk.le)

private theorem no_fixed_returns {Y : Set M3} (hm : MinimalFamily Flow Y) (hr : Represented Y)
    {y : M3} (hy : y ∈ Y) (hd : y.det ≠ 0) (hn : NoNull y) (hi : IndependentImage (gram y))
    (h : ∀ᶠ k in nhds (1 : M3), k * y ∈ Y → gram k = J) : False := by
  obtain ⟨B, hb, hbi, -, hs⟩ := independent_form hd hi
  have hp : ∀ᶠ k in nhds (1 : M3), k * y ∈ Y → ∃ b, gram k = pencil b :=
    h.mono fun k hk hmem => ⟨0, hk hmem⟩
  rcases cone_dichotomy hb with ⟨a, d, he⟩ | ht
  · obtain ⟨k, γ, t, hk, hγ, -, hky, hf⟩ := transverse_return hm hr hy hd hn hp h 1
    have hJ := hk (hky.symm ▸ hm.right (hm.left ⟨t, rfl⟩ hy) hγ)
    have he' : pull B (shear (-t)) = B := by
      apply ext_value (IsSymm_congr _ _ hb) hb
      intro v
      rw [quadForm_congr, he, he, ← quadForm_congr J, ← pull, J, pencil_shear]
      simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hh := symmetry_return hd hγ hky hJ hs
    rw [he'] at hh
    exact hf (flag_of_invariance he (cone_coeff_ne hb hbi he) hJ hh)
  obtain ⟨U, T, hu, ht'⟩ := large_cone ht
  obtain ⟨k, γ, t, ⟨hk, hk'⟩, hγ, hT, hky, -⟩ :=
    transverse_return hm hr hy hd hn hp (Filter.inter_mem hu h) T
  have hJ := hk' (hky.symm ▸ hm.right (hm.left ⟨t, rfl⟩ hy) hγ)
  exact ht' k hk t hT (symmetry_return hd hγ hky hJ hs)

/-- Let `A` admit an independent image. In a minimal shear family with compact
representatives and Gram matrices in `hull A`, an invertible member `y`
without nonzero integer null columns cannot have its Gram matrix isolated
in `hull A`. -/
theorem not_isolated {Y : Set M3} (hm : MinimalFamily Flow Y) (hr : Represented Y)
    {y A : M3} (hy : y ∈ Y) (hd : y.det ≠ 0) (hn : NoNull y) (hi : IndependentImage A)
    (hY : ∀ x ∈ Y, gram x ∈ hull A) :
    ¬ ∀ᶠ X in nhds (gram y), X ∈ hull A → X = gram y := by
  intro hiso
  obtain ⟨X, hx, γ, hγ, rfl⟩ := mem_closure_iff_nhds.mp (hY y hy) _ hiso
  have he := hx (subset_closure ⟨γ, hγ, rfl⟩)
  have hi' : IndependentImage (gram y) := he ▸ hi.change hγ
  apply no_fixed_returns hm hr hy hd hn hi'
  have hc : Continuous (fun k : M3 => gram (k * y)) := by unfold gram pull; fun_prop
  have ht := hc.tendsto 1
  rw [one_mul] at ht
  refine (ht.eventually hiso).mono fun k hk hky => ?_
  have h := hk (hY _ hky)
  change pull J (k * y) = pull J y at h
  rw [pull_mul] at h
  exact (pull_cancel (gram k) hd).symm.trans
    ((congrArg (fun m => pull m y⁻¹) h).trans (pull_cancel _ hd))

end MathlibExt.Dynamics.IndefiniteValues
