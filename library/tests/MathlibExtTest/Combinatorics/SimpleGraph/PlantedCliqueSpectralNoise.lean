/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueSpectralNoise
import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueOutsideDegrees

open MeasureTheory Filter Real SimpleGraph
open scoped Topology Matrix.Norms.L2Operator

-- One constant works for a varying sequence of plant locations and sizes, even empty plants.
example : ∃ K > (0 : ℝ), ∀ S : (n : ℕ) → Finset (Fin n),
    Tendsto (fun n => ((plantedCliqueModel n).conditionalLaw (S n)).toMeasure.real
      {G | K * √n < ‖G.plantedCliqueNoiseMatrix (S n)‖}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := plantedCliqueModel_noise_spectral_tail
  refine ⟨2 * C, by positivity, fun S => ?_⟩
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (by simpa using hz.const_mul 4)
  filter_upwards [eventually_ge_atTop 1] with n hn using (h n hn (S n)).2

-- Full masking gives zero noise, even on graphs not in the planted law's support.
example {n : ℕ} (G : SimpleGraph (Fin n)) : G.plantedCliqueNoiseMatrix Finset.univ = 0 := by
  classical
  ext i j
  simp [plantedCliqueNoiseMatrix_apply]

-- Check the explicit cutoff against the existing outside-degree estimate. No independence
-- between the two failure events is assumed. The recovery map only sees the graph.
open Classical in
example {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (recover : SimpleGraph (Fin n) → Finset (Fin n))
    (hrec : ∀ G : SimpleGraph (Fin n), ‖G.plantedCliqueNoiseMatrix S‖ ≤ 36 * √n →
      (∀ v ∉ S, ((S.filter (G.Adj v)).card : ℝ) ≤ 5 / 8 * S.card) → recover G = S) :
    ((plantedCliqueModel n).conditionalLaw S).toMeasure.real {G | recover G ≠ S} ≤
      2 * exp (-(n : ℝ)) + n * exp (-(S.card : ℝ) / 32) := by
  let noise : Set (SimpleGraph (Fin n)) := {G | 36 * √n < ‖G.plantedCliqueNoiseMatrix S‖}
  let deg : Set (SimpleGraph (Fin n)) :=
    {G | ∃ v ∉ S, 5 / 8 * (S.card : ℝ) < (S.filter (G.Adj v)).card}
  have hsub : {G | recover G ≠ S} ⊆ noise ∪ deg := by
    intro G hG
    change G ∈ noise ∨ G ∈ deg
    by_contra hn
    obtain ⟨hnoise, hdeg⟩ := not_or.mp hn
    apply hG (hrec G (le_of_not_gt hnoise) ?_)
    exact fun v hv => le_of_not_gt fun hd => hdeg ⟨v, hv, hd⟩
  have h := PlantedNoise.noise_bound S (sqrt_nonneg n)
  rw [sq_sqrt (Nat.cast_nonneg n), show (18 : ℝ) * (√n + √n) = 36 * √n by ring] at h
  exact (measureReal_mono hsub).trans ((measureReal_union_le noise deg).trans
    (add_le_add (h.trans (by linarith [exp_pos (-(n : ℝ))])) (plantedCliqueModel_outsideDegree_tail S hS)))
