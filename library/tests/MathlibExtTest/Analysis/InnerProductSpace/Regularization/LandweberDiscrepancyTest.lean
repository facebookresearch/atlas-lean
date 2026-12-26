/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.Regularization.LandweberDiscrepancy

/-!
# Clients of preconditioned Landweber iteration and the discrepancy rule
-/

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

private abbrev realIdentity : ℝ →L[ℝ] ℝ := .id ℝ ℝ

private lemma preconditionedLandweber_id_id_one_succ (g : ℝ) (n : ℕ) :
    realIdentity.preconditionedLandweber realIdentity 1 0 g (n + 1) = g := by
  rw [preconditionedLandweber_succ]
  simp [realIdentity]

-- Use both clauses of the theorem with noisy data, including actual stops as δ tends to zero.
private theorem realIdentity_stops_and_tendsto :
    (∃! n : ℕ, realIdentity.IsLandweberDiscrepancy realIdentity 1 (3 / 2) 1 0 2 n) ∧
    Tendsto (fun δ : ℝ => ‖realIdentity.preconditionedLandweber realIdentity 1 0 (1 + δ) 1 - 1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have horth (x : ℝ) : x ∈ realIdentity.kerᗮ := by
    rw [show realIdentity.ker = ⊥ from LinearMap.ker_id, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  have hnorm : 1 * ‖realIdentity.comp realIdentity‖ < 2 := by
    rw [realIdentity, id_comp, one_mul]
    exact (norm_id_le (𝕜 := ℝ) (E := ℝ)).trans_lt (by norm_num)
  have hpos : (realIdentity.comp realIdentity).IsPositive := by
    simp [realIdentity, isPositive_id]
  have h := realIdentity.existsUnique_landweberDiscrepancy_and_tendsto realIdentity 0 1 1 1 (3 / 2)
    (by infer_instance) rfl hpos hpos (by norm_num) hnorm hnorm (by norm_num) rfl
    (horth 1) (horth 0)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hposδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hinit (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
      (3 / 2 : ℝ) * δ < ‖realIdentity 0 - (1 + δ)‖ := by
    simp only [map_zero, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < 1 + δ)]
    linarith
  refine ⟨h.1 1 2 (by norm_num) (by norm_num [Real.norm_eq_abs])
    (by norm_num [realIdentity, Real.norm_eq_abs]), h.2 (fun δ => 1 + δ) (fun _ => 1) ?_ ?_⟩
  · filter_upwards [hposδ, hsmall] with δ hδ hδ'
    refine ⟨?_, hinit δ hδ hδ'⟩
    rw [show (1 : ℝ) - (1 + δ) = -δ by ring, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
  · filter_upwards [hposδ, hsmall] with δ hδ hδ'
    refine (isLandweberDiscrepancy_succ_iff realIdentity realIdentity 1 (3 / 2) δ 0 (1 + δ) 0).2 ?_
    rw [preconditionedLandweber_id_id_one_succ, preconditionedLandweber_zero]
    exact ⟨by simpa [realIdentity] using (show 0 ≤ (3 / 2 : ℝ) * δ by positivity),
      hinit δ hδ hδ'⟩

-- Scaling the preconditioner changes the update. An exact threshold hit is accepted.
private theorem realIdentity_accepts_threshold_equality :
    realIdentity.IsLandweberDiscrepancy ((2 : ℝ) • realIdentity) (1 / 4) (3 / 2) (2 / 3) 0 2 1 := by
  apply (isLandweberDiscrepancy_succ_iff realIdentity ((2 : ℝ) • realIdentity)
    (1 / 4) (3 / 2) (2 / 3) 0 2 0).2
  rw [preconditionedLandweber_succ]
  norm_num [realIdentity, smul_apply, Real.norm_eq_abs]

-- Equality at the initial residual precludes a positive stopping index.
private theorem realIdentity_no_stop_at_initial_threshold (n : ℕ) :
    ¬ realIdentity.IsLandweberDiscrepancy realIdentity 1 (3 / 2) 1 0 (3 / 2) n := by
  cases n with
  | zero => exact fun hn => (Nat.lt_irrefl 0) hn.1
  | succ n =>
    rw [isLandweberDiscrepancy_succ_iff]
    cases n with
    | zero => norm_num [realIdentity, Real.norm_eq_abs]
    | succ n =>
      simp only [preconditionedLandweber_id_id_one_succ]
      norm_num [realIdentity, Real.norm_eq_abs]

-- With the identity operator, halving preconditioner, step size one, initial point `2`
-- and zero target, the residuals are `2, 1, 1 / 2, ...`. The weak current comparison
-- accepts index `1` (residual `1 ≤ 1`) while the strict preceding comparison
-- (`1 < 2`) is what excludes later indices.
private theorem halving_iterates (n : ℕ) :
    preconditionedLandweber (ContinuousLinearMap.id ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 2 0 n = 2 / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [preconditionedLandweber_succ, ih]
    simp [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    field_simp
    ring

private theorem halving_discrepancy_at_one :
    IsLandweberDiscrepancy (ContinuousLinearMap.id ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 1 1 2 0 1
    ∧ ¬ IsLandweberDiscrepancy (ContinuousLinearMap.id ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 1 1 2 0 2
    ∧ ¬ IsLandweberDiscrepancy (ContinuousLinearMap.id ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 1 1 2 0 0 := by
  have hres : ∀ n : ℕ,
      ‖ContinuousLinearMap.id ℝ ℝ
          (preconditionedLandweber (ContinuousLinearMap.id ℝ ℝ)
            ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 2 0 n) - 0‖ = 2 / 2 ^ n := by
    intro n
    rw [halving_iterates]
    simp [ContinuousLinearMap.id_apply, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / 2 ^ n)]
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · rw [hres]
    norm_num
  · rw [hres]
    norm_num
  · rw [isLandweberDiscrepancy_succ_iff]
    intro h
    rw [hres, hres] at h
    norm_num at h
  · intro h
    exact (Nat.lt_irrefl 0) h.1

end ContinuousLinearMap
