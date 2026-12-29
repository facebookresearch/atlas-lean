/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShellabilityHardness

/-!
# Tests of the reduction from SAT to SHELLABILITY

The definitions of SHELLABILITY are checked on small complexes, the constructed instances on small
graphs, and the reduction on yes-instances, no-instances and malformed bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary

example (d : ℕ) (hd : 2 ≤ d) : Cslib.Complexity.PolyManyOneRed satDec (shellabilityDec d) :=
  satDec_polyManyOneRed_shellability d hd

/-! ### The definitions on small complexes -/

-- Two triangles with a common edge are shellable.
example : ShellabilityFeasible 2 [[0, 1, 2], [1, 2, 3]] := by
  refine (shellabilityFeasible_iff_attach (by decide) (by rw [wellFormed_iff]; decide)).2
    ⟨[{0, 1, 2}, {1, 2, 3}], by decide, by decide, ?_⟩
  unfold Attach
  decide

-- The boundary of a tetrahedron is shellable. Its last triangle meets the others in three edges.
example : ShellabilityFeasible 2 [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] := by
  refine (shellabilityFeasible_iff_attach (by decide) (by rw [wellFormed_iff]; decide)).2
    ⟨[{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}], by decide, by decide, ?_⟩
  unfold Attach
  decide

-- Two triangles with only one common vertex are not shellable.
example : ¬ ShellabilityFeasible 2 [[0, 1, 2], [2, 3, 4]] := by
  rw [shellabilityFeasible_iff_attach (by decide) (by rw [wellFormed_iff]; decide)]
  rintro ⟨l, hn, hl, h⟩
  have hlen : l.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hl]; decide
  obtain ⟨⟨G, hG, hc⟩, -⟩ := h ⟨1, by omega⟩ (by simp)
  have hmem : ∀ F ∈ l, F = {0, 1, 2} ∨ F = {2, 3, 4} := fun F hF => by
    have : F ∈ facetSets [[0, 1, 2], [2, 3, 4]] := hl ▸ by simpa using hF
    simpa [facetSets] using this
  have hne : ({0, 1, 2} ∩ {2, 3, 4} : Finset ℕ).card ≠ 2 := by decide
  have hne' : ({2, 3, 4} ∩ {0, 1, 2} : Finset ℕ).card ≠ 2 := by decide
  have h0 : ({0, 1, 2} ∩ {0, 1, 2} : Finset ℕ).card ≠ 2 := by decide
  have h1 : ({2, 3, 4} ∩ {2, 3, 4} : Finset ℕ).card ≠ 2 := by decide
  rcases hmem _ (List.getElem_mem (l := l) (n := 1) (by omega)) with h2 | h2 <;>
    rcases hmem G (List.mem_of_mem_take (by simpa using hG)) with h3 | h3 <;>
    simp only [Fin.getElem_fin, h2, h3] at hc
  exacts [h0 hc, hne hc, hne' hc, h1 hc]

/-! ### The instances of small graphs -/

-- The cap, one triangle at `y 0`, and nothing else.
example : (facetList 0 0 []).length = 19 := by decide

-- For one edge on two vertices: the cap, the triangle at `y 2`, six discs with six triangles each,
-- twelve more triangles from the subdivisions, and three triangles that contain both poles.
example : (facetList 0 2 [(0, 1)]).length = 70 := by decide

-- In dimension four, every facet also contains the vertices `0` and `1`.
example : ∀ σ ∈ facetList 2 1 [], σ.length = 5 ∧ 0 ∈ σ ∧ 1 ∈ σ := by decide

-- The complete graph on three vertices has a proper coloring. Edges may be repeated or reversed.
example : ShellabilityFeasible 2 (facetList 0 3 [(0, 1), (1, 2), (2, 0), (0, 2), (0, 1)]) :=
  (feasible_facetList_iff (by decide)).2
    ⟨fun u => if u = 0 then 0 else if u = 1 then 1 else 2, by unfold ColProper; decide⟩

-- The complete graph on four vertices has none.
example : ¬ ShellabilityFeasible 5
    (facetList 3 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  rw [feasible_facetList_iff (m := 3) (by decide)]
  rintro ⟨col, h⟩
  simp only [ColProper, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ne_eq, Fin.ext_iff] at h
  omega

/-! ### The reduction on boundary cases -/

-- One reduction must tell the empty conjunction from a conjunction with an empty clause, and from
-- the empty bit string, which encodes no formula.
example (d : ℕ) (hd : 2 ≤ d) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    shellabilityDec d (f (encodeCNF [])) = true ∧
    shellabilityDec d (f (encodeCNF [[]])) = false ∧ shellabilityDec d (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_shellability d hd
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

end MetaMathlibExt.Complexity.NPComplete.Shellability
