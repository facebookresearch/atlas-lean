/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativeExact
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestConcreteSizeSolver
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.CompletePatternCallPolynomial
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortExact
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockMetricTransport

@[expose] public section

/-! # The final relative-search parameters -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.ClosestRelativeDriver

lemma completeLeafBound (b : Bool) : LeafBound b CompletePatternCall.majorantCoefficient 20 := by
  intro n qs r k row hl
  exact CompletePatternCall.time_le_majorant b r qs row hl

noncomputable def finalSizeSolver (b : Bool) :=
  concreteSolver b CompletePatternCall.majorantCoefficient 20 (completeLeafBound b)

/- The fixed relative search meets the exact raw statement whenever its metric is correct. -/
lemma relative_mode_time (b : Bool) (hMetric : ∀ n d, b = true → BlockPairMetricAt n d) :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w, let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves (selectedRelativeMove b)) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d+2)^(c*(d+1))) :=
  Cslib.Complexity.ClosestAssembly.closest_time_of_search (selectedRelativeMove b)
    (namedSearch (finalSizeSolver b) (sizeCoeff b CompletePatternCall.majorantCoefficient) 26
      (by intro x r k; exact le_rfl) hMetric).toSearch

/- The element swap metric has a finite multitape solver with the requested running-time bound. -/
theorem closest_swap_time :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w, let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves .swap) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d+2)^(c*(d+1))) :=
  relative_mode_time false (fun _ _ h => by cases h)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
