/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WeightedSCJParsimony
import Domains.Biology.Phylogenetics.WeightedSCJParsimonyCost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for weighted SCJ small parsimony

A root with two leaves and three markers. The root has two candidate adjacencies,
`{(0, true), (1, false)}` with weight `1` and `{(0, true), (2, false)}` with weight `1/2`, which
share the extremity `(0, true)`; each leaf's genome is one of them. The tests check: the three
labelings; the objective of every map with a given set at the root and the genomes at the
leaves; for `α = 1/2`, that keeping the heavier adjacency at the root is optimal and keeping none
is not; for `α = 0`, that the objective of that labeling is `2`; that restricting the optimal
labeling to the component of `(0, true)` of the global adjacency graph gives an optimal labeling
of the restricted instance. Written as finite data, the instance is well formed, clean and
without unary nodes, has two leaves, is laid out in memory as `Cost.input` says on the words
checked, and is accepted by the decision problem at `α = 0` with the budget `2`; the same data
with a weight above `1` are rejected.

## Main results

* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherry_isOptimal`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherry_not_isOptimal_empty`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherry_objective_zero`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherry_restrict_isOptimal`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherryData_accepted`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherryData_clean`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherryData_noUnary`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherryData_leafCount`
* `DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony.cherryData_input`
-/

namespace DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony

open Domains.Biology.Phylogenetics.WeightedSCJParsimony Finset

/-- The adjacency `{(0, true), (1, false)}`. -/
abbrev adjL : Sym2 (Fin 3 × Bool) := s((0, true), (1, false))

/-- The adjacency `{(0, true), (2, false)}`. -/
abbrev adjR : Sym2 (Fin 3 × Bool) := s((0, true), (2, false))

theorem adjL_ne_adjR : adjL ≠ adjR := by decide

/-- The root `0` with the leaves `1` and `2`. -/
noncomputable def cherry : Instance 3 (Fin 3) where
  parent v := if v = 0 then none else some 0
  adj v := if v = 0 then {adjL, adjR} else if v = 1 then {adjL} else {adjR}
  weight v a := if v = 0 ∧ a = adjL then 1 else if v = 0 ∧ a = adjR then 1 / 2 else 0

/-- The map with the set `S` at the root and the leaves' genomes at the leaves. -/
def withRoot (S : Finset (Sym2 (Fin 3 × Bool))) : Fin 3 → Finset (Sym2 (Fin 3 × Bool)) :=
  fun v => if v = 0 then S else if v = 1 then {adjL} else {adjR}

theorem cherry_isLeaf (v : Fin 3) : cherry.IsLeaf v ↔ v ≠ 0 := by
  rw [Instance.isLeaf_iff]
  fin_cases v <;> decide

theorem cherry_adjacencies : cherry.adjacencies = {adjL, adjR} := by
  rw [Instance.adjacencies_def]
  decide

/-- The two candidates of the root share the extremity `(0, true)`. -/
theorem not_isConsistent_pair : ¬ IsConsistent ({adjL, adjR} : Finset (Sym2 (Fin 3 × Bool))) :=
  fun h => absurd (isConsistent_iff.mp h ((0 : Fin 3), true) ((1 : Fin 3), false)
    ((2 : Fin 3), false) (by simp) (by simp)) (by decide)

theorem isConsistent_singleton (a : Sym2 (Fin 3 × Bool)) : IsConsistent {a} := by
  rw [isConsistent_iff]
  intro x y z hy hz
  rw [mem_singleton] at hy hz
  rw [← hz] at hy
  exact Sym2.congr_right.mp hy

/-- The labelings are the three consistent choices of candidates at the root. -/
theorem cherry_isLabeling_iff (lab : Fin 3 → Finset (Sym2 (Fin 3 × Bool))) :
    cherry.IsLabeling lab ↔ ∃ S ∈ ({∅, {adjL}, {adjR}} : Finset (Finset (Sym2 (Fin 3 × Bool)))),
      lab = withRoot S := by
  rw [Instance.isLabeling_iff]
  constructor
  · intro h
    have h1 : lab 1 = {adjL} := (h 1).1 ((cherry_isLeaf 1).mpr (by decide))
    have h2 : lab 2 = {adjR} := (h 2).1 ((cherry_isLeaf 2).mpr (by decide))
    obtain ⟨hsub, hcons⟩ := (h 0).2 fun h0 => (cherry_isLeaf 0).mp h0 rfl
    have hmem : lab 0 ∈ ({adjL, adjR} : Finset (Sym2 (Fin 3 × Bool))).powerset :=
      mem_powerset.mpr hsub
    have hpow : ({adjL, adjR} : Finset (Sym2 (Fin 3 × Bool))).powerset =
        {∅, {adjL}, {adjR}, {adjL, adjR}} := by decide
    rw [hpow] at hmem
    have hne : lab 0 ≠ {adjL, adjR} := fun he => not_isConsistent_pair (he ▸ hcons)
    refine ⟨lab 0, ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hmem ⊢
      tauto
    · funext v
      fin_cases v
      · rfl
      · exact h1
      · exact h2
  · rintro ⟨S, hS, rfl⟩ v
    simp only [mem_insert, mem_singleton] at hS
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have hv0 : v ≠ 0 := (cherry_isLeaf v).mp hv
      fin_cases v
      · exact absurd rfl hv0
      · rfl
      · rfl
    · have hv0 : v = 0 := by simpa [cherry_isLeaf] using hv
      subst hv0
      rcases hS with rfl | rfl | rfl
      · exact ⟨empty_subset _, isConsistent_iff.mpr fun x y z hy => absurd hy (notMem_empty _)⟩
      · exact ⟨by decide, isConsistent_singleton _⟩
      · exact ⟨by decide, isConsistent_singleton _⟩

/-- The objective of `withRoot S`, for any finite set `S`: `α` times the sum of the weights, `1`
for `adjL` and `1/2` for `adjR`, of those of the two that are not in `S`, plus `2 (1 - α)`. It
depends on `S` only through the memberships of `adjL` and `adjR`. -/
theorem cherry_objective (α : ℝ) (S : Finset (Sym2 (Fin 3 × Bool))) :
    cherry.objective α (withRoot S) =
      α * ((if adjL ∈ S then 0 else 1) + (if adjR ∈ S then 0 else 1 / 2)) + (1 - α) * 2 := by
  rw [Instance.objective_def, cherry_adjacencies, Fin.sum_univ_three, sum_pair adjL_ne_adjR,
    sum_pair adjL_ne_adjR, sum_pair adjL_ne_adjR]
  simp only [cherry, withRoot, adjL_ne_adjR, adjL_ne_adjR.symm, Fin.isValue, ↓reduceIte,
    mem_singleton, and_true, and_false, one_ne_zero, Fin.reduceEq, Option.elim_none,
    Option.elim_some, iff_true, iff_false]
  by_cases hL : adjL ∈ S <;> by_cases hR : adjR ∈ S <;> simp [hL, hR] <;> ring

/-- For `α = 1/2`, keeping the heavier candidate at the root is optimal. -/
theorem cherry_isOptimal : cherry.IsOptimal (1 / 2) (withRoot {adjL}) := by
  refine (Instance.isOptimal_iff _).mpr
    ⟨(cherry_isLabeling_iff _).mpr ⟨{adjL}, by simp, rfl⟩, fun lab hlab => ?_⟩
  obtain ⟨S, hS, rfl⟩ := (cherry_isLabeling_iff lab).mp hlab
  simp only [mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl <;>
    simp only [cherry_objective, notMem_empty, mem_singleton, adjL_ne_adjR, adjL_ne_adjR.symm,
      ↓reduceIte] <;> norm_num

/-- For `α = 1/2`, keeping neither candidate at the root is not optimal. -/
theorem cherry_not_isOptimal_empty : ¬ cherry.IsOptimal (1 / 2) (withRoot ∅) := by
  intro h
  have := ((Instance.isOptimal_iff _).mp h).2 (withRoot {adjL})
    ((Instance.isOptimal_iff _).mp cherry_isOptimal).1
  simp only [cherry_objective, notMem_empty, mem_singleton, adjL_ne_adjR.symm, ↓reduceIte] at this
  norm_num at this

/-- For `α = 0`, the objective of `withRoot {adjL}` is `2`. -/
theorem cherry_objective_zero : cherry.objective 0 (withRoot {adjL}) = 2 := by
  rw [Instance.objective_zero cherry (withRoot {adjL}) fun v => by
    rw [cherry_adjacencies]
    fin_cases v <;> decide]
  have h : (∑ v, (cherry.parent v).elim 0 fun u =>
      (withRoot {adjL} u \ withRoot {adjL} v).card +
        (withRoot {adjL} v \ withRoot {adjL} u).card) = 2 := by
    decide
  rw [h]
  norm_num

open Classical in
/-- Restricting the optimal labeling to the component of `(0, true)` gives an optimal labeling of
the restricted instance. -/
theorem cherry_restrict_isOptimal :
    (cherry.restrict (cherry.adjacencyGraph.connectedComponentMk (0, true))).IsOptimal (1 / 2)
      fun v => (withRoot {adjL} v).filter
        (· ∈ (cherry.adjacencyGraph.connectedComponentMk (0, true)).supp.sym2) := by
  obtain ⟨e, he⟩ := cherry.exists_optimal_equiv_pi (1 / 2)
  have h := (e ⟨_, cherry_isOptimal⟩ (cherry.adjacencyGraph.connectedComponentMk (0, true))).2
  rwa [he] at h

/-- The instance as finite data: the root lists both candidates with the weights `1/1` and
`1/2`, and each leaf lists its genome. -/
def cherryData : RawInstance :=
  (3, [(0, [(((0, true), (1, false)), (1, 1)), (((0, true), (2, false)), (1, 2))]),
    (0, [(((0, true), (1, false)), (0, 1))]),
    (0, [(((0, true), (2, false)), (0, 1))])])

-- The decision procedures for the nested quantifiers below exceed the default instance size.
set_option synthInstance.maxSize 512 in
theorem cherryData_wellFormed : cherryData.WellFormed := by
  rw [RawInstance.wellFormed_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Instance.isLeaf_iff, RawInstance.toInstance_parent, RawInstance.toInstance_adj,
    RawInstance.toAdjacency_def, isConsistent_iff]
  decide

/-- The labeling of the finite data keeping the root's first candidate. -/
noncomputable def cherryDataLabeling :
    Fin cherryData.2.length → Finset (Sym2 (Fin cherryData.1 × Bool)) :=
  fun v => if v.1 = 2 then cherryData.toInstance.adj v else cherryData.toInstance.adj ⟨1, by decide⟩

set_option synthInstance.maxSize 512 in
/-- The finite data with the budget `2` are accepted at `α = 0`. -/
theorem cherryData_accepted :
    weightedSCJDec 0 (MetaMathlibExt.BitstringEncoding.bitEncode (cherryData, (2, 1), (2, 1))) =
      true := by
  rw [weightedSCJDec_bitEncode]
  refine ⟨cherryData_wellFormed, cherryDataLabeling, ?_, ?_⟩
  · simp only [Instance.isLabeling_iff, Instance.isLeaf_iff, isConsistent_iff,
      RawInstance.toInstance_parent, RawInstance.toInstance_adj, RawInstance.toAdjacency_def,
      cherryDataLabeling]
    decide
  · have hsub : ∀ v, cherryDataLabeling v ⊆ cherryData.toInstance.adjacencies := by
      intro v a ha
      rw [Instance.mem_adjacencies]
      unfold cherryDataLabeling at ha
      split_ifs at ha
      · exact ⟨v, ha⟩
      · exact ⟨_, ha⟩
    rw [Instance.objective_zero _ _ hsub]
    have h : (∑ v, (cherryData.toInstance.parent v).elim 0 fun u =>
        (cherryDataLabeling u \ cherryDataLabeling v).card +
          (cherryDataLabeling v \ cherryDataLabeling u).card) = 2 := by
      simp only [RawInstance.toInstance_parent, RawInstance.toInstance_adj,
        RawInstance.toAdjacency_def, cherryDataLabeling]
      decide
    rw [h]
    norm_num

set_option synthInstance.maxSize 512 in
/-- The finite data are clean: every entry names an adjacency and no node names one twice. -/
theorem cherryData_clean : Cost.Clean cherryData := by
  rw [Cost.clean_iff]
  simp only [RawInstance.toAdjacency_def]
  decide

set_option synthInstance.maxSize 512 in
/-- The leaves of the finite data are the nodes `1` and `2`. -/
theorem cherryData_isLeaf (v : Fin cherryData.2.length) :
    cherryData.toInstance.IsLeaf v ↔ v.1 ≠ 0 := by
  rw [Instance.isLeaf_iff]
  simp only [RawInstance.toInstance_parent]
  revert v
  decide

/-- The finite data have no unary nodes: the root is the parent of both leaves. -/
theorem cherryData_noUnary : Cost.NoUnary cherryData.toInstance := by
  rw [Cost.noUnary_iff]
  intro v hv
  have hv0 : v.1 = 0 := by simpa [cherryData_isLeaf] using hv
  have hv' : v = ⟨0, by decide⟩ := Fin.ext hv0
  subst hv'
  refine le_trans ?_ (Finset.card_le_card (s := {⟨1, by decide⟩, ⟨2, by decide⟩}) ?_)
  · rw [Finset.card_pair (by decide)]
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RawInstance.toInstance_parent]
    rcases hu with rfl | rfl <;> decide

/-- The finite data have two leaves. -/
theorem cherryData_leafCount : Cost.leafCount cherryData.toInstance = 2 := by
  rw [Cost.leafCount_def, Finset.card_eq_two]
  refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, ?_⟩
  ext v
  simp only [Finset.mem_filter, cherryData_isLeaf, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  revert v
  decide

/-- The memory layout of the finite data at `α`: word `0` holds `α`, words `1`, `2` and `3`
hold the `3` markers, the `3` nodes and the `4` entries, word `5` holds the parent index `0` of
node `1`, and word `4 + 3 + 7 + 6` holds the denominator `2` of the second entry. -/
theorem cherryData_input (α : ℝ) :
    Cost.input α cherryData 0 = α ∧ Cost.input α cherryData 1 = 3 ∧
      Cost.input α cherryData 2 = 3 ∧ Cost.input α cherryData 3 = 4 ∧
      Cost.input α cherryData 5 = 0 ∧ Cost.input α cherryData (4 + 3 + 7 + 6) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Cost.input_def, Cost.taggedEntries_def, Cost.entryWord_def, cherryData, List.finRange]

/-- The same data with the root's first weight raised to `2/1`, which is not in `[0, 1]`. -/
def heavyData : RawInstance :=
  (3, [(0, [(((0, true), (1, false)), (2, 1)), (((0, true), (2, false)), (1, 2))]),
    (0, [(((0, true), (1, false)), (0, 1))]),
    (0, [(((0, true), (2, false)), (0, 1))])])

/-- The data with a weight above `1` are rejected for every `α` and every budget. -/
theorem heavyData_rejected (α : ℝ) (a₁ b₁ a₂ b₂ : ℕ) :
    weightedSCJDec α (MetaMathlibExt.BitstringEncoding.bitEncode (heavyData, (a₁, b₁), (a₂, b₂))) =
      false := by
  rw [Bool.eq_false_iff, ne_eq, weightedSCJDec_bitEncode]
  rintro ⟨hwf, -⟩
  obtain ⟨-, -, hw, -⟩ := (RawInstance.wellFormed_iff heavyData).mp hwf
  exact absurd (hw ⟨0, by decide⟩ _ List.mem_cons_self) (by decide)

end DomainsTest.Biology.Phylogenetics.WeightedSCJParsimony
