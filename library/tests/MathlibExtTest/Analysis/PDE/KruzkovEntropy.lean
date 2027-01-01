/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.KruzkovEntropy
import MathlibExt.Analysis.ScalarConservationLaw

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted
open MathlibExt.Analysis.KruzkovEntropyWanted

-- A constant state solves the problem with matching data, even for a nonconstant flux.
example {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) {F : ℝ → E n} (hF : LocallyLipschitz F)
    (c : ℝ) : (IsKruzkovEntropySolution T F (fun _ => c) (fun _ _ => c)).val := by
  refine ⟨hn, hT, hF, memLp_top_const c, memLp_top_const c, ?_, ?_⟩
  · intro k φ hφ _
    -- The entropy and entropy flux are constant, so the weak identity gives equality.
    let q := Real.sign (c - k) • (F c - F k)
    have hc : IsClassicalC1Solution T (fun _ => q) (fun _ => |c - k|) (fun _ _ => |c - k|) := by
      refine ⟨contDiffOn_const, ?_, fun _ => rfl, memLp_top_const _⟩
      intro x t _
      exact ⟨fun _ => differentiableAt_const _, by simp [partialDeriv]⟩
    have hw := classical_C1_solution_is_integral_weak_solution hn hT contDiff_const
      (memLp_top_const _) hc
    have hid := hw.2.2.2 φ ⟨hφ.1, hφ.2.1, fun _ hz => (hφ.2.2 hz).2⟩
    have hzero (x : E n) : φ (spacetimePoint x 0) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      simpa [spacetimePoint] using (hφ.2.2 hz).1
    simpa [hzero, q, Finset.mul_sum, mul_assoc] using hid.ge
  · refine ⟨∅, empty_subset _, measure_empty, fun R _ => ?_⟩
    simp

-- All radii share the same exceptional set of times.
example {n : ℕ} {T : ℝ} {F : ℝ → E n} {u₀ : E n → ℝ} {u : E n → ℝ → ℝ}
    (h : (IsKruzkovEntropySolution T F u₀ u).val) :
    ∃ N : Set ℝ, N ⊆ Ioo 0 T ∧ volume N = 0 ∧ ∀ R : ℝ, 0 < R →
      Tendsto (fun t => ∫ x in {x | ‖x‖ ≤ R}, |u x t - u₀ x|) (𝓝[>] 0 ⊓ 𝓟 Nᶜ) (𝓝 0) :=
  h.2.2.2.2.2.2

-- An empty time interval cannot satisfy the predicate vacuously.
example {n : ℕ} (F : ℝ → E n) (u₀ : E n → ℝ) (u : E n → ℝ → ℝ) :
    ¬(IsKruzkovEntropySolution 0 F u₀ u).val :=
  fun h => (lt_irrefl 0) h.2.1
