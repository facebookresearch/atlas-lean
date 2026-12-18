/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ConfigurationModelSIRLimitEquations

/-!
# Tests for the configuration-model limit equations

For a degree law concentrated at two, the limiting equation is linear on the positive
half-line. The explicit exponential trajectory checks the root, the sign on either side,
and the solution assertions.
-/

namespace ConfigurationModelSIRLimitEquationsTest

open Filter Set Topology
open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

private def degreeLaw (k : ℕ) : ℝ := if k = 2 then 1 else 0

private noncomputable def trajectory (t : ℝ) : ℝ :=
  2 / 3 + (1 / 3) * Real.exp (-(3 / 2) * t)

private lemma infectiveHalfEdges (x : ℝ) :
    hI (1 / 2) 2 0 1 1 degreeLaw x = x * (3 * x - 2) := by
  simp only [hI, hS]
  rw [tsum_eq_single 2]
  · norm_num [degreeLaw]
    ring
  · intro k hk
    simp [degreeLaw, hk]

private lemma trajectory_solution : IsThetaSolution (1 / 2) 2 0 1 1 degreeLaw trajectory := by
  refine ⟨by norm_num [trajectory], fun t _ => ?_⟩
  have ht : 0 < trajectory t := by unfold trajectory; positivity
  have hd := ((((hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))).exp).const_mul (1 / 3 : ℝ)).const_add
    (2 / 3 : ℝ)
  apply hd.hasDerivWithinAt.congr_deriv
  rw [pI, infectiveHalfEdges]
  field_simp [ht.ne']
  simp only [trajectory, id_eq]
  ring_nf

/-- The degree-two law with the stated limits gives root `2 / 3` and an explicit solution. -/
example (d : (n : ℕ) → Fin n → ℕ) (x₀ : (n : ℕ) → Fin n → Fin 3)
    (h : Conditions d x₀ degreeLaw (1 / 2) (1 / 2) 0 2 2 1 1 0 1) :
    (2 / 3 : ℝ) ∈ Ioo 0 1 ∧ hI (1 / 2) 2 0 1 1 degreeLaw (2 / 3) = 0 ∧
      (∀ x ∈ Ioc (2 / 3 : ℝ) 1, 0 < hI (1 / 2) 2 0 1 1 degreeLaw x) ∧
      (∀ x ∈ Ioo (0 : ℝ) (2 / 3), hI (1 / 2) 2 0 1 1 degreeLaw x < 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, hI (1 / 2) 2 0 1 1 degreeLaw x = 0 → x = 2 / 3) ∧
      IsThetaSolution (1 / 2) 2 0 1 1 degreeLaw trajectory ∧
      (∀ φ, IsThetaSolution (1 / 2) 2 0 1 1 degreeLaw φ → EqOn φ trajectory (Ici 0)) ∧
      (∀ t, 0 ≤ t → trajectory t ∈ Ioc (2 / 3 : ℝ) 1) ∧
      AntitoneOn trajectory (Ici 0) ∧ Tendsto trajectory atTop (𝓝 (2 / 3)) := by
  obtain ⟨r, hr, hz, hpos, hneg, hroot, θ, hθ, huniq, hrange, hanti, hlim⟩ :=
    limit_equations d x₀ degreeLaw (1 / 2) (1 / 2) 0 2 2 1 1 0 1 1 h
      (by norm_num) (by norm_num) (by norm_num)
  have he : (2 / 3 : ℝ) = r := hroot _
    (by constructor <;> norm_num) (by rw [infectiveHalfEdges]; norm_num)
  subst r
  have htraj := huniq trajectory trajectory_solution
  refine ⟨hr, hz, hpos, hneg, hroot, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(htraj (show (0 : ℝ) ∈ Ici 0 from le_rfl)).trans hθ.1, fun t ht => ?_⟩
    have hd := (hθ.2 t ht).congr_of_mem (fun _ hs => htraj hs) ht
    simpa only [htraj ht] using hd
  · exact fun φ hφ t ht => (huniq φ hφ ht).trans (htraj ht).symm
  · exact fun t ht => htraj ht ▸ hrange t ht
  · intro s hs t ht hst
    rw [htraj hs, htraj ht]
    exact hanti hs ht hst
  · exact hlim.congr' ((eventually_ge_atTop 0).mono fun _ ht => (htraj ht).symm)

end ConfigurationModelSIRLimitEquationsTest
