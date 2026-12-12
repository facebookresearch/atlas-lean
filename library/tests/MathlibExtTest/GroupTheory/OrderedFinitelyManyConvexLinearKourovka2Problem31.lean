/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31

/-!
# Counterexample to linearity with finitely many convex subgroups

The test extracts a nontrivial ordered group with finitely many convex subgroups that admits
no faithful finite-dimensional representation over any field.
-/

namespace MathlibExtTest.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31

open MathlibExt.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31Wanted

example : ∃ (G : Type) (_ : Group G) (r : G → G → Prop),
    IsStrictTotalOrder G r ∧
    (∀ a b c : G, r b c → r (a * b) (a * c) ∧ r (b * a) (c * a)) ∧
    {H : Subgroup G | ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ g : G, r h₁ g → r g h₂ → g ∈ H}.Finite ∧
    Nontrivial G ∧
    ∀ (K : Type) [Field K] (n : ℕ) (f : G →* GL (Fin n) K), ¬ Function.Injective f := by
  classical
  have h := orderableFinitelyManyConvexIsLinear_refuted
  unfold orderableFinitelyManyConvexIsLinear at h
  push Not at h
  obtain ⟨G, grp, ⟨r, hr, hm, hfin⟩, hn⟩ := h
  let := grp
  have ht : Nontrivial G := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hs
    let := hs
    exact hn ℚ inferInstance 2 (1 : G →* GL (Fin 2) ℚ)
      (fun a b _ => Subsingleton.elim a b)
  exact ⟨G, grp, r, hr, hm, hfin, ht, hn⟩

end MathlibExtTest.GroupTheory.OrderedFinitelyManyConvexLinearKourovka2Problem31
