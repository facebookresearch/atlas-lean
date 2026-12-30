/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.ConjugacyClass

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

variable {G k : Type} [Group G] [Field k]

-- At the initial cutoff the whole Sylow subgroup is the only class to check.
example (p : ℕ) (S : Subgroup G) (w : G → kˣ) (hk : ∀ a ∈ rhoInfty p S, w a = 1)
    [Finite G] (q : ℕ) (hq : Nat.card S ≤ q + 1) :
    HasRepresentatives p q S w := by
  intro D hd hc
  have e := Subgroup.eq_of_le_of_card_ge hd (by omega)
  subst D
  refine ⟨1, (Endotrivial.conj_one S).le, ?_⟩
  rw [Endotrivial.conj_one]
  exact hk

-- Conjugating twice keeps the class unchanged.
example (D : Subgroup G) (g h : G) :
    ((D.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom).conjugateSubgroups =
      D.conjugateSubgroups := (same_class h _).trans (same_class g D)

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
