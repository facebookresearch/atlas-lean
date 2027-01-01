/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.IsomorphismRelaxations.BooleanIsomorphism

/-! # Tests for Boolean isomorphism and the system B-ISO -/

open CSLibExt.Computability.WLIdentification CSLibExt.Computability.IsomorphismRelaxations

namespace CSLibExtTest.Computability.IsomorphismRelaxations.BooleanIsomorphism

/- The graph on `n` vertices with no edges. -/
private abbrev edgeless (n : ℕ) : Graph where
  order := n
  graph := ⊥

-- Every graph is Boolean isomorphic to itself, through the identity matrix.
example (G : Graph) : BooleanIsomorphic G G :=
  ⟨(· = ·), fun a => ⟨a, rfl⟩, fun b => ⟨b, rfl⟩,
    Relation.comp_eq.trans Relation.eq_comp.symm, Relation.comp_eq.trans Relation.eq_comp.symm⟩

-- The edgeless graphs on two and on three vertices are Boolean isomorphic, through the all-ones
-- matrix, although their orders differ.
example : BooleanIsomorphic (edgeless 2) (edgeless 3) := by
  refine ⟨fun _ _ => True, fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩, ?_, ?_⟩
  · funext a b
    simp [Relation.Comp, SimpleGraph.bot_adj]
  · funext a b
    apply propext
    revert a b
    simp only [Relation.Comp, SimpleGraph.compl_adj, SimpleGraph.bot_adj, not_false_eq_true,
      and_true, true_and]
    decide

-- The edgeless graphs on one and on two vertices are not Boolean isomorphic: the complement
-- equation fails at the first vertex of each.
example : ¬BooleanIsomorphic (edgeless 1) (edgeless 2) := by
  rintro ⟨X, -, hcol, -, hc⟩
  obtain ⟨a, ha⟩ := hcol 1
  have hr : Relation.Comp X (edgeless 2).graphᶜ.Adj 0 0 :=
    ⟨1, by rwa [Subsingleton.elim a 0] at ha, by simp⟩
  rw [← hc] at hr
  obtain ⟨a', h1, -⟩ := hr
  simp [Subsingleton.elim a' 0] at h1

end CSLibExtTest.Computability.IsomorphismRelaxations.BooleanIsomorphism
