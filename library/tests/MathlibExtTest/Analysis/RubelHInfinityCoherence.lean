/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RubelHInfinityCoherence

/-!
# Tests for intersections of finitely generated ideals of `H^∞`
-/

namespace MathlibExtTest.Analysis.RubelHInfinityCoherence

open MathlibExt.Analysis.RubelHInfinityCoherenceWanted

-- The common multiples of two bounded holomorphic functions form a finitely generated ideal.
example (f g : HInfinity) :
    ∃ s : Finset HInfinity, ∀ h, h ∈ Ideal.span (s : Set HInfinity) ↔ f ∣ h ∧ g ∣ h := by
  obtain ⟨s, hs⟩ := RubelProblem524_holds (Ideal.span {f}) (Ideal.span {g}) ⟨{f}, by simp⟩
    ⟨{g}, by simp⟩
  exact ⟨s, fun h => by rw [hs, Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]⟩

-- The result extends to finite families of ideals, the empty family included.
example {ι : Type*} (s : Finset ι) (I : ι → Ideal HInfinity) (hI : ∀ i ∈ s, (I i).FG) :
    (s.inf I).FG :=
  Finset.inf_induction (p := Ideal.FG) Module.Finite.fg_top
    (fun _ h _ h' => RubelProblem524_holds _ _ h h') hI

end MathlibExtTest.Analysis.RubelHInfinityCoherence
