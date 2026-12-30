/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.TightPLSReduction

/-!
# Tests for PLS reductions and tight PLS reductions

The identity maps form a tight PLS reduction from every problem to itself, and a PLS reduction in
the sense of `IsPLSReduction` gives `PLSRed`.
-/

namespace CSLibExtTest.Computability.Complexity.TightPLSReduction

open Cslib.SearchProblemsWanted MetaMathlibExt.ComplexityTheory.PolyTime

-- The identity maps form a PLS reduction from every problem to itself.
example (P : PLSProblem) : IsPLSReduction P P (fun x => x) Prod.snd :=
  isPLSReduction_iff.2 ⟨polyId, snd, fun _ hx => ⟨hx, fun _ hs => hs, fun _ hs => hs⟩⟩

-- The identity maps form a tight PLS reduction, with `R x` the feasible solutions of `x`: every
-- point of an improving path from a feasible point is feasible, so such a path has no interior
-- outside `R x` and at most one step.
example (P : PLSProblem) : IsTightPLSReduction P P (fun x => x) Prod.snd := by
  refine isTightPLSReduction_iff.2
    ⟨isPLSReduction_iff.2 ⟨polyId, snd, fun _ hx => ⟨hx, fun _ hs => hs, fun _ hs => hs⟩⟩,
      fun x => {q | P.feasible x q = true}, Prod.snd, snd, fun x hx => ⟨fun _ hq => hq, ?_,
      fun _ hp => ⟨hp, rfl⟩, ?_⟩⟩
  · intro q hq
    simp only [PLSProblem.solutions, hx, ↓reduceIte, Bool.and_eq_true] at hq
    exact hq.1
  · intro q k hstep h0 hk hint
    rcases k with _ | _ | k
    · exact Or.inl rfl
    · exact Or.inr (hstep 0 (by omega))
    · exact absurd (P.improves x (q 0) (q 1) hx h0 (hstep 0 (by omega))).1
        (hint 1 (by omega) (by omega))

-- A PLS reduction gives a reduction in the sense of `PLSRed`, which constrains only the images
-- of local optima.
example (P Q : PLSProblem) (f : List Bool → List Bool) (g : List Bool × List Bool → List Bool)
    (h : IsPLSReduction P Q f g) : PLSRed P Q := by
  obtain ⟨hf, hg, hx⟩ := isPLSReduction_iff.1 h
  exact ⟨f, g, hf, hg, fun x hv => ⟨(hx x hv).1, (hx x hv).2.2⟩⟩

end CSLibExtTest.Computability.Complexity.TightPLSReduction
