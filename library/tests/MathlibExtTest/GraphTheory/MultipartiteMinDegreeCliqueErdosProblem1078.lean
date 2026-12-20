/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary cases of Haxell's multipartite clique theorem -/

namespace MathlibExtTest.GraphTheory.MultipartiteMinDegreeClique

open SimpleGraph MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted

-- Two disjoint edges between two classes of size two attain the threshold exactly.
private def matching : SimpleGraph (Fin 2 × Fin 2) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 = y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem matching_degree (v : Fin 2 × Fin 2) : (matching.neighborSet v).ncard = 1 := by
  obtain ⟨i,j⟩ := v
  have he : matching.neighborSet (i,j) = {((1 - i : Fin 2),j)} := by
    ext w
    obtain ⟨a,b⟩ := w
    change (i ≠ a ∧ j = b) ↔ (a,b) = (1-i,j)
    fin_cases i <;> fin_cases a <;> simp [eq_comm]
  simp [he]

example : ¬ matching.CliqueFree 2 := by
  apply multipartiteMinDegreeClique_holds 2 2 (by decide) (by decide) matching
  · exact fun _ _ h => h.1
  · intro v
    rw [matching_degree]
    norm_num

-- Positive part size cannot be omitted: on two empty classes the numerical degree premise
-- is vacuous, but an injective copy of the two-clique cannot exist.
example : (⊥ : SimpleGraph (Fin 2 × Fin 0)).CliqueFree 2 :=
  cliqueFree_of_card_lt (by simp)

/--
info: 'MathlibExt.GraphTheory.MultipartiteMinDegreeCliqueErdosProblem1078Wanted.multipartiteMinDegreeClique_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms multipartiteMinDegreeClique_holds

end MathlibExtTest.GraphTheory.MultipartiteMinDegreeClique
