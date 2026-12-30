/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDTendstoStandardizedSpanningBlocks

/-!
# Standardized spanning counts for two blocks and the empty family
-/

open MeasureTheory ProbabilityTheory Filter ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
open WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace DomainsTest.Biology.PopulationGenetics.Coalescent
namespace DetectableIBDTendstoStandardizedSpanningBlocks

example (n : ℕ → ℕ) (N w : ℕ → ℝ) (h : Regime n N w)
    (hs : ∀ᶠ k in atTop, ∀ i : Fin 2, ConditionalSign (law (2 * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s))) :
    TendstoInDistribution (fun k ω =>
      normalizedCenteredSum (law (2 * n k)) (fun s : LineagePair (n k) =>
        hit .spanning (N k) (w k) (blockPair (0 : Fin 2) s)) ω -
      normalizedCenteredSum (law (2 * n k)) (fun s : LineagePair (n k) =>
        hit .spanning (N k) (w k) (blockPair (1 : Fin 2) s)) ω) atTop
      (fun x : Fin 2 → ℝ => x 0 - x 1) (fun k => law (2 * n k))
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := by
  exact (tendsto_standardized_spanning_blocks 2 n N w h hs).continuous_comp
    (g := fun x : Fin 2 → ℝ => x 0 - x 1) (by fun_prop)

example (n : ℕ → ℕ) (N w : ℕ → ℝ) (h : Regime n N w) :
    TendstoInDistribution (fun k (_ : Outcome (0 * n k)) (i : Fin 0) => Fin.elim0 i)
      atTop id (fun k => law (0 * n k)) (Measure.pi fun _ : Fin 0 => gaussianReal 0 1) := by
  have H := tendsto_standardized_spanning_blocks 0 n N w h
    (Eventually.of_forall fun _ i => Fin.elim0 i)
  exact H.congr (fun _ => Eventually.of_forall fun _ => funext fun i => Fin.elim0 i)
    (Eventually.of_forall fun _ => rfl)

end DetectableIBDTendstoStandardizedSpanningBlocks
end DomainsTest.Biology.PopulationGenetics.Coalescent
