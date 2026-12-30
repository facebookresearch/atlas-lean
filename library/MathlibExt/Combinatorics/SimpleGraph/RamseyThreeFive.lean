/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`SqueezeBench/Problems/Ramsey3/README.md` (leansolving/SqueezeBench):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: P. Manrique, H. Xia, S. Szeider.
The theorem statement restates the value R(3,5) = 14 in the “Known values” table at
commit e2e19eef093a77882da57f348def029533ec2d5e for the repository's graph Ramsey number.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/CycleCliqueRamsey.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source file and the applicable license files name no copyright holder or authors.
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound

/-!
# The Ramsey numbers R(3, 3) and R(3, 5)

Every graph on six vertices contains a triangle in the graph or its complement.
The five-cycle and its complement have no triangles, so six is sharp.

Every triangle-free graph on fourteen vertices has five independent vertices.
The circulant graph on thirteen vertices with jumps one and five shows that this bound is sharp.
Together these give `SimpleGraph.graphRamsey_three_three` and `graphRamsey_three_five`.

## References

* R. E. Greenwood and A. M. Gleason, [*Combinatorial Relations and Chromatic
  Graphs*](https://doi.org/10.4153/CJM-1955-001-4), Canadian Journal of Mathematics 7 (1955),
  1–7, Theorem 1 for R(3, 3) and §3 for R(3, 5). The six-vertex argument in §1 comes from
  the March 1953 William Lowell Putnam Mathematical Competition, as reported by L. E. Bush,
  *The William Lowell Putnam Mathematical Competition*, American Mathematical Monthly 60 (1953),
  539–542.
* OpenAI, [`OAI.CycleClique.thm_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CycleCliqueRamsey.lean#L23-L27),
  exceptional (3, 3) case. The two formulations agree because the three-cycle is the complete
  graph on three vertices (`SimpleGraph.cycleGraph_three_eq_top`).
* The Lean proof of `SimpleGraph.graphRamsey_three_three` reuses
  `SimpleGraph.card_lt_six_of_cliqueFree_three_three` and `SimpleGraph.cliqueFree_of_sublistsLen`
  from `MathlibExt.Combinatorics.SimpleGraph.Ramsey` and follows the infimum argument of
  `graphRamsey_three_five` in this module (`MathlibExt.Combinatorics.SimpleGraph.RamseyThreeFive`).
-/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

open _root_.SimpleGraph
open MathlibExt.Combinatorics.RamseyErdosLowerBound (classicalRamsey_mono)

section UpperBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

/-- The Ramsey property for `(s, t)` holds at `n` exactly when no graph `G` on `n` vertices has
both `G` free of `s`-cliques and `Gᶜ` free of `t`-cliques. -/
private lemma classicalRamsey_iff_not_cliqueFree {s t n : ℕ} :
    classicalRamsey s t n ↔ ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ Gᶜ.CliqueFree t) := by
  simp only [classicalRamsey, ← not_cliqueFree_iff_top_isContained, not_and_or]

private lemma ramsey_at_fourteen : classicalRamsey 3 5 14 := by
  classical
  refine classicalRamsey_iff_not_cliqueFree.2 fun G h => ?_
  have hd := degree_lt_of_cliqueFree_three h.1 h.2 0
  obtain ⟨ht, hi⟩ := induce_nonneighbors_cliqueFree (v := 0) h.1 h.2
  have hc := card_lt_nine_of_cliqueFree_three_four ht hi
  rw [card_neighborSet_eq_degree, degree_compl, Fintype.card_fin] at hc
  omega

end UpperBound

private lemma not_ramsey_at_thirteen : ¬ classicalRamsey 3 5 13 := by
  let G := circulantGraph ({1, 5} : Set (Fin 13))
  have ht : G.CliqueFree 3 := cliqueFree_of_sublistsLen G (by decide +kernel)
  have hi : Gᶜ.CliqueFree 5 := cliqueFree_of_sublistsLen Gᶜ (by decide +kernel)
  exact fun h => classicalRamsey_iff_not_cliqueFree.1 h G ⟨ht, hi⟩

/-- If the Ramsey property for `(s, t)` holds at `n + 1` but fails at `n`, then
`graphRamsey s t = n + 1`. -/
private lemma graphRamsey_eq_succ {s t n : ℕ} (h : classicalRamsey s t (n + 1))
    (h' : ¬ classicalRamsey s t n) : graphRamsey s t = n + 1 := by
  rw [graphRamsey_eq_sInf]
  exact (Nat.sInf_upward_closed_eq_succ_iff (s := {m : ℕ | classicalRamsey s t m})
    (fun _ _ hle hm => classicalRamsey_mono hle hm) n).2 ⟨h, h'⟩

/-- **The value of $R(3, 5)$.** The classical Ramsey number $R(3, 5)$ equals $14$.

Source: Greenwood and Gleason (1955), op. cit.; Radziszowski, DS1;
OEIS A000791; listed in SqueezeBench `SqueezeBench/Problems/Ramsey3/README.md`. -/
public theorem graphRamsey_three_five : graphRamsey 3 5 = 14 :=
  graphRamsey_eq_succ ramsey_at_fourteen not_ramsey_at_thirteen

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

namespace SimpleGraph

open MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted
  (classicalRamsey_iff_not_cliqueFree graphRamsey_eq_succ)

/-- **The triangle–triangle Ramsey number is six.** Every graph on six vertices contains a
triangle or has a triangle in its complement. Five vertices do not suffice, as the cycle on
five vertices and its complement are both triangle-free. This is the exceptional triangle case
of the cycle–clique Ramsey formula, since the cycle on three vertices is the complete graph.

Source: [cycle–clique Ramsey numbers, exceptional $(3,3)$ case](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CycleCliqueRamsey.lean#L23-L27).

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source. -/
public theorem graphRamsey_three_three : graphRamsey 3 3 = 6 := by
  have h₆ : classicalRamsey 3 3 6 := classicalRamsey_iff_not_cliqueFree.2 fun G h =>
    (Nat.lt_irrefl 6) (by simpa only [Fintype.card_fin] using
      card_lt_six_of_cliqueFree_three_three h.1 h.2)
  have h₅ : ¬ classicalRamsey 3 3 5 := by
    have ht : (cycleGraph 5).CliqueFree 3 := cliqueFree_of_sublistsLen _ (by decide +kernel)
    have hc : (cycleGraph 5)ᶜ.CliqueFree 3 := cliqueFree_of_sublistsLen _ (by decide +kernel)
    exact fun h => classicalRamsey_iff_not_cliqueFree.1 h (cycleGraph 5) ⟨ht, hc⟩
  exact graphRamsey_eq_succ h₆ h₅

end SimpleGraph
