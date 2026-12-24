/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlmostFinitelyPresentedKourovka6Problem35

/-!
# Consequences of the counterexample to Kourovka Problem 6.35
-/

open MathlibExt.GroupTheory.AlmostFinitelyPresentedKourovka6Problem35Wanted

example : ∃ (G : Type) (_ : Group G) (n : ℕ) (f : FreeGroup (Fin n) →* G)
    (S : Finset (FreeGroup (Fin n))),
    Function.Surjective f ∧
      f.ker = Subgroup.normalClosure (S : Set (FreeGroup (Fin n))) ⊔ ⁅f.ker, f.ker⁆ ∧
      Infinite G ∧ ¬ f.ker.IsFinitelyNormallyGenerated := by
  classical
  by_contra h
  apply almostFinitelyPresentedIsFinitelyPresented_refuted
  intro G hG n f hsurj hrel
  obtain ⟨S, hS⟩ := hrel
  rcases finite_or_infinite G with hfin | hinf
  · infer_instance
  · by_cases hker : f.ker.IsFinitelyNormallyGenerated
    · exact ⟨n, f, hsurj, hker⟩
    · exact (h ⟨G, hG, n, f, S, hsurj, hS, hinf, hker⟩).elim
