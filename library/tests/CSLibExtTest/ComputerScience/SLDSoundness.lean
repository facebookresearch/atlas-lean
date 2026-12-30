/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SLDSoundness

/-!
# Consequences of sound SLD resolution
-/

namespace Cslib.LogicProgramming.SLD

open FirstOrder.Language

variable {L : FirstOrder.Language} {P : Set (Clause L)} {a b : Atom L}

-- A model falsifying one computed answer rules out that answer for a two-atom query.
example {M : Type} [L.Structure M] [Nonempty M]
    (model : ∀ c ∈ P, ∀ v : ℕ → M, (clauseFormula c).Realize v)
    (d : List (Step L)) (v : ℕ → M)
    (h : ¬ (atomFormula (b.subst (composedSubstitution d))).Realize v) :
    ¬ Successful P [a, b] d := by
  intro hd
  exact h ((sld_soundness L P).1 _ _ hd M model _ (by simp [computedInstance]) v)

-- Any Herbrand countermodel excludes every refutation of the ground goal.
example [Nonempty L.Constants] (ha : a.vars = ∅) (I : Set (Atom L))
    (hI : IsModel (groundInstances P) I) (h : a ∉ I) (d : List (Step L)) :
    ¬ Successful P [a] d := by
  intro hd
  have hm := (sld_soundness.{_, _, 0} L P).2 a ha ⟨d, hd⟩
  exact h (Set.mem_sInter.mp hm I hI)

end Cslib.LogicProgramming.SLD
