/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.FiniteTypeBranchingRiccati

namespace WantedExt.Probability.FiniteTypeBranchingRiccatiWanted.Test

open Matrix ProbabilityTheory

private lemma zero_isRateMatrix : IsRateMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) where
  nonneg_of_ne _ _ _ := le_refl 0
  sum_row _ := by simp

/-- Positive test for `finiteTypeBranchingRiccati_global_solution`: on a 1-state space with
`A = 0`, `γ = 2`, and `f = 1`, the unique solution of `u' = -u²` on `[0, ∞)` is
`u t 0 = (1 + t)⁻¹`, giving `u 1 0 = 1 / 2`. -/
example : ∃ u : ℝ → Fin 1 → ℝ, u 1 0 = 1 / 2 ∧
    ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ u t 0 ∧ u t 0 ≤ (ctmcTransition (0 : Matrix (Fin 1) (Fin 1) ℝ) t *ᵥ
      (fun _ => 1)) 0 := by
  obtain ⟨u, _, hu0, _, huniq, hbounds⟩ := finiteTypeBranchingRiccati_global_solution
    (0 : Matrix (Fin 1) (Fin 1) ℝ) zero_isRateMatrix 2 (by norm_num) (fun _ => 1)
    (fun _ => by norm_num)
  let v : ℝ → Fin 1 → ℝ := fun t => (1 + t)⁻¹ • (1 : Fin 1 → ℝ)
  have hv_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v
      ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v t - (2 / 2 : ℝ) • (v t ^ 2)) (Set.Ici 0) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    have h1 := ((hasDerivAt_id t).const_add 1).inv ht1
    have hpi : HasDerivAt v ((-1 / (1 + t) ^ 2) • (1 : Fin 1 → ℝ)) t :=
      h1.smul_const (1 : Fin 1 → ℝ)
    refine hpi.hasDerivWithinAt.congr_deriv ?_
    ext i
    simp [v, neg_div, one_div, inv_pow]
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Ici 0) := by
    have hcd : ContDiffOn ℝ 1 (fun s : ℝ => (1 + s)⁻¹) (Set.Ici 0) := by
      refine ContDiffOn.inv (contDiffOn_const.add contDiffOn_id) fun s hs => by
        linarith [Set.mem_Ici.1 hs]
    exact contDiffOn_pi.2 fun _ => by simpa [v] using hcd
  have heq : Set.EqOn v u (Set.Ici 0) := huniq v hv_c1 (by ext i; simp [v]) hv_deriv
  refine ⟨u, ?_, fun t ht => ⟨(hbounds t ht 0).1, (hbounds t ht 0).2.1⟩⟩
  rw [← heq (by norm_num : (1 : ℝ) ∈ Set.Ici 0)]
  norm_num [v]

/-- Negative boundary test for `finiteTypeBranchingRiccati_global_solution`: when the
nonnegativity hypothesis `∀ i, 0 ≤ f i` is dropped (`f = -1` on `Fin 1` with `A = 0`, `γ = 2`),
no function `u` with `u 0 = f` satisfies `0 ≤ u t i` on `[0, ∞)`. -/
example : ¬ ∃ u : ℝ → Fin 1 → ℝ, u 0 = (fun _ => -1) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin 1, 0 ≤ u t i := by
  rintro ⟨u, hu0, hnn⟩
  have h := hnn 0 (by norm_num) 0
  rw [hu0] at h
  norm_num at h

end WantedExt.Probability.FiniteTypeBranchingRiccatiWanted.Test
