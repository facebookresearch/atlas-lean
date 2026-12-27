/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveParallelFixedMachinesWeightedCompletionTime

/-!
# Fixed-processor reduction tests

Exercise the reduction with two and three processors. With three processors, satisfiable and
contradictory nonempty CNFs give accepted and rejected scheduling instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveParallelFixedMachinesWeightedCompletionTime

open MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (preemptiveParallelFixedMachinesWeightedCompletionTimeDec 2) :=
  satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime 2 (by decide)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x =
      preemptiveParallelFixedMachinesWeightedCompletionTimeDec 3 (f x) :=
  satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime 3 (by decide)

example : ∃ y, preemptiveParallelFixedMachinesWeightedCompletionTimeDec 3 y = true := by
  classical
  let φ : Cslib.CookLevin.CNF := [[(0, true)], [(1, false)]]
  have hs : Cslib.CookLevin.CNFSat φ := by
    refine ⟨fun n => decide (n = 0), ?_⟩
    simp [φ]
  have hd : Cslib.CookLevin.satDec (Cslib.CookLevin.encodeCNF φ) = true := by
    change (if ∃ ψ, Cslib.CookLevin.encodeCNF ψ = Cslib.CookLevin.encodeCNF φ ∧
      Cslib.CookLevin.CNFSat ψ then true else false) = true
    rw [ite_eq_left ⟨φ, rfl, hs⟩]
  obtain ⟨f, -, he⟩ :=
    satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime 3 (by decide)
  exact ⟨f (Cslib.CookLevin.encodeCNF φ), (he _).symm.trans hd⟩

example : ∃ y, preemptiveParallelFixedMachinesWeightedCompletionTimeDec 3 y = false := by
  classical
  let φ : Cslib.CookLevin.CNF := [[(0, true)], [(0, false)]]
  have hn : ¬ Cslib.CookLevin.CNFSat φ := by
    rintro ⟨v, hv⟩
    have ht : v 0 = true := by simpa using hv [(0, true)] (by simp [φ])
    have hf : v 0 = false := by simpa using hv [(0, false)] (by simp [φ])
    rw [ht] at hf
    cases hf
  have hd : Cslib.CookLevin.satDec (Cslib.CookLevin.encodeCNF φ) = false := by
    change (if ∃ ψ, Cslib.CookLevin.encodeCNF ψ = Cslib.CookLevin.encodeCNF φ ∧
      Cslib.CookLevin.CNFSat ψ then true else false) = false
    rw [ite_eq_right (by
      rintro ⟨ψ, he, hs⟩
      exact hn (Cslib.CookLevin.encodeCNF_injective he ▸ hs))]
  obtain ⟨f, -, he⟩ :=
    satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime 3 (by decide)
  exact ⟨f (Cslib.CookLevin.encodeCNF φ), (he _).symm.trans hd⟩

end CSLibExtTest.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeSatDecPolyManyOneRedPreemptiveParallelFixedMachinesWeightedCompletionTime
