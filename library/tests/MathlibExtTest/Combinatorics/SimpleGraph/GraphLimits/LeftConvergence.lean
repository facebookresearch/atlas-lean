/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.CutDistanceEqZeroIff
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LeftConvergence

/-! Tests for the equivalence of left convergence and cut-distance convergence. -/

namespace MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.LeftConvergence

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open Filter MeasureTheory Topology

private lemma isGraphon_const {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : IsGraphon fun _ _ => c :=
  ⟨measurable_const, fun _ _ => rfl, fun _ _ => hc⟩

private lemma density_const {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (c : ℝ) :
    graphonHomDensity F (fun _ _ => c) =
      ∏ i : Fin k, ∏ j : Fin k, if i < j ∧ F.Adj i j then c else 1 := by
  simp [graphonHomDensity, measureReal_def, Real.volume_Icc_pi]

-- For constant graphons, convergence in the cut distance is convergence of the values: the edge
-- density recovers the value, and every density is a continuous function of it.
example {c : ℕ → ℝ} {d : ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => cutDistance (fun _ _ => c n) fun _ _ => d) atTop (𝓝 0) ↔
      Tendsto c atTop (𝓝 d) := by
  rw [← tendsto_graphonHomDensity_iff_tendsto_cutDistance (W := fun n _ _ => c n)
    (fun n => isGraphon_const (hc n)) (isGraphon_const hd)]
  constructor
  · intro h
    simpa (config := { decide := true }) [density_const, Fin.prod_univ_two] using
      h 2 (⊤ : SimpleGraph (Fin 2))
  · intro h k F _
    simp only [density_const]
    refine tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_
    split_ifs
    · exact h
    · exact tendsto_const_nhds

-- Limits in the cut distance are unique up to cut distance zero.
example {W : ℕ → ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℝ} (hW : ∀ n, IsGraphon (W n)) (hU : IsGraphon U)
    (hV : IsGraphon V) (hWU : Tendsto (fun n => cutDistance (W n) U) atTop (𝓝 0))
    (hWV : Tendsto (fun n => cutDistance (W n) V) atTop (𝓝 0)) : cutDistance U V = 0 :=
  (cutDistance_eq_zero_iff hU hV).2 fun k F _ => tendsto_nhds_unique
    ((tendsto_graphonHomDensity_iff_tendsto_cutDistance hW hU).2 hWU k F)
    ((tendsto_graphonHomDensity_iff_tendsto_cutDistance hW hV).2 hWV k F)

end MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.LeftConvergence
