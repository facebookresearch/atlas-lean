/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AncestralConfigurationLattice
import Mathlib.Data.List.Permutation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the lattice of root ancestral configurations

On Lappo and Rosenberg's examples: the labeled topology `(((a, b), c), (d, e))` of their Figure 3
has `6` root configurations, least element the five leaf lineages and greatest element the two
root children, and labeled histories such as `(f, g, h)` (here with the root last); the balanced
tree on eight leaves of their Figure 4 has `25` root configurations. Coalescence steps join
sibling lineages only. On the tree of their Figure 1, the realizations (A) and (B), as matching
coalescent histories, have the root configurations `{g, h, i}` and `{a, b, h, i}`. On Figure 3, the
join of `{f, c, d, e}` and `{a, b, c, h}` is `{f, c, h}`, and there are exactly three maximal
chains. The boundary case of two leaves has a single root configuration; for a single leaf the
construction gives one empty configuration and one empty labeled history.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.AncestralConfigurationLattice

open Domains.Biology.PopulationGenetics.AncestralConfiguration
open MathlibExt.Biology.Phylogenetics.TreeCount MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree

/-- The labeled topology `(((a, b), c), (d, e))` of Lappo and Rosenberg's Figure 3: `a, b, c, d,
e` are at the addresses `[0, 0, 0], [0, 0, 1], [0, 1], [1, 0], [1, 1]` (`false = 0`), and its
internal nodes `f, g, h` and the root at `[0, 0], [0], [1], []`. -/
abbrev fig3 : PlaneTree (Fin 5) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- The balanced labeled topology on eight leaves of Lappo and Rosenberg's Figure 4. -/
abbrev fig4 : PlaneTree (Fin 8) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))
    (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 6) (.leaf 7)))

/-- A cherry: two leaves. -/
abbrev cherry : PlaneTree (Fin 2) :=
  .node (.leaf 0) (.leaf 1)

example : leafNodes fig3 =
    {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]} := by
  decide

example : internalNodes fig3 = {[], [false], [false, false], [true]} := by
  decide

/-- The least root configuration of Figure 3 is the configuration `{a, b, c, d, e}` of all leaf
lineages, and the greatest is the configuration `{g, h}` of the two root children. -/
example : (⊥ : RootConfig fig3).1 =
      {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]} ∧
    (⊤ : RootConfig fig3).1 = {[false], [true]} := by
  obtain ⟨-, -, hbot, htop, -⟩ := rootConfig_lattice_maxChains_labeledHistories
    (.node (.node (.leaf (0 : Fin 5)) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))
  exact ⟨hbot.trans (by decide), htop⟩

/-- Coalescing `a` and `b` into `f` is a coalescence step from `{a, b, c, d, e}` to
`{f, c, d, e}`. -/
example : CoalescenceStep fig3
    {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]}
    {[false, false], [false, true], [true, false], [true, true]} := by
  decide

/-- Lineages that are not siblings do not coalesce: `b` and `c` cannot be joined. -/
example : ¬ CoalescenceStep fig3
    {[false, false, false], [false, false, true], [false, true], [true, false], [true, true]}
    {[false, false, false], [false], [true, false], [true, true]} := by
  decide

/-- Lower sets of a finite partial order, as finsets closed downwards. -/
noncomputable def lowerSetEquiv (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P] :
    LowerSet P ≃ {s : Finset P // ∀ a ∈ s, ∀ b, b ≤ a → b ∈ s} := by
  classical
  exact
  { toFun D := ⟨(D : Set P).toFinset, fun a ha b hba => by
      simpa using D.lower hba (by simpa using ha)⟩
    invFun s := ⟨(s.1 : Set P), fun a b hba ha => s.2 a ha b hba⟩
    left_inv D := by ext; simp
    right_inv s := Subtype.ext (Finset.ext fun a => by
      simp only [Set.mem_toFinset]
      exact Iff.rfl) }

/-- Figure 3 has `c(S) = 6` root configurations. -/
example : Nat.card (RootConfig fig3) = 6 := by
  rw [Nat.card_congr ((RootConfig.orderIso fig3).toEquiv.trans (lowerSetEquiv _)),
    Nat.card_eq_fintype_card]
  decide

/-- The balanced tree on eight leaves of Figure 4 has `c(S) = 25` root configurations. -/
example : Nat.card (RootConfig fig4) = 25 := by
  rw [Nat.card_congr ((RootConfig.orderIso fig4).toEquiv.trans (lowerSetEquiv _)),
    Nat.card_eq_fintype_card]
  decide

/-- Three labeled histories of Figure 3, as examples: `f, g, h`, `f, h, g` and `h, f, g`, followed
by the root; each node comes after its descendants. -/
example : [⟨[false, false], by decide⟩, ⟨[false], by decide⟩, ⟨[true], by decide⟩, ⟨[], by decide⟩]
      ∈ labeledHistories fig3 ∧
    [⟨[false, false], by decide⟩, ⟨[true], by decide⟩, ⟨[false], by decide⟩, ⟨[], by decide⟩]
      ∈ labeledHistories fig3 ∧
    [⟨[true], by decide⟩, ⟨[false, false], by decide⟩, ⟨[false], by decide⟩, ⟨[], by decide⟩]
      ∈ labeledHistories fig3 := by
  decide

/-- `g` before its descendant `f` is not a labeled history, and neither is a list missing the
root. -/
example : [⟨[false], by decide⟩, ⟨[false, false], by decide⟩, ⟨[true], by decide⟩, ⟨[], by decide⟩]
      ∉ labeledHistories fig3 ∧
    [⟨[false, false], by decide⟩, ⟨[false], by decide⟩, ⟨[true], by decide⟩]
      ∉ labeledHistories fig3 := by
  decide

/-- Boundary case: a cherry has a single root configuration, the two leaf lineages, which is both
the least and the greatest element. -/
example : (⊥ : RootConfig cherry) = ⊤ := by
  obtain ⟨-, -, hbot, htop, -⟩ :=
    rootConfig_lattice_maxChains_labeledHistories (.leaf (0 : Fin 2)) (.leaf 1)
  exact RootConfig.ext (hbot.trans (htop.trans (by decide)).symm)

/-- Boundary case: for a single leaf the construction gives one root configuration, the empty one
(`{∅}`, not the empty set of configurations that Disanto and Rosenberg use at a leaf). -/
example : rootConfigs (PlaneTree.leaf (0 : Fin 1)) = {∅} := by
  ext c
  rw [mem_rootConfigs_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨D, rfl⟩
    ext x
    simp only [mem_cutOf, nodes, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h, h', -⟩
    exact h' h
  · rintro rfl
    refine ⟨⊥, Finset.ext fun x => ?_⟩
    simp only [mem_cutOf, nodes, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨h, h', -⟩
    exact h' h

/-- Boundary case: a single leaf has one labeled history, the empty list, which has no root to
end with. -/
example : labeledHistories (PlaneTree.leaf (0 : Fin 1)) = {[]} := by
  ext h
  rw [Set.mem_singleton_iff]
  constructor
  · intro _
    cases h with
    | nil => rfl
    | cons u _ => exact absurd u.2 (by simp [internalNodes])
  · rintro rfl
    decide

open MathlibExt.Biology.PopulationGenetics.CoalescentHistories

/-- The labeled topology `((a, b), ((c, d), (e, f)))` of Lappo and Rosenberg's Figure 1: its
internal nodes `g, ℓ, h, i` and the root `m` are at `[0], [1], [1, 0], [1, 1], []`. -/
abbrev fig1 : PlaneTree (Fin 6) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5)))

/-- Realization (A) of Figure 1: `g` and `h` coalesce on their own branches, `i` on the branch
above `ℓ`, and `ℓ` and `m` on the root branch. -/
def realA : MatchingCoalescentHistory fig1.shape :=
  .ofPrefix (fun u => match u.1 with
    | [true] => []
    | [true, true] => [true]
    | p => p) (by decide) (by decide)

/-- Realization (B) of Figure 1: `g` and `ℓ` coalesce on the root branch, `h` on the branch above
`ℓ`, and `i` on its own branch. -/
def realB : MatchingCoalescentHistory fig1.shape :=
  .ofPrefix (fun u => match u.1 with
    | [false] => []
    | [true] => []
    | [true, false] => [true]
    | p => p) (by decide) (by decide)

/-- In realization (A) the root configuration is `{g, h, i}`. -/
example : rootConfig realA = {[false], [true, false], [true, true]} := by
  decide

/-- In realization (B) the root configuration is `{a, b, h, i}`. -/
example : rootConfig realB = {[false, false], [false, true], [true, false], [true, true]} := by
  decide

/-- Placing the node `h` of Figure 1 on the branch of the leaf `c`, below `h`, breaks condition
(a): the leaf `d` below `h` is not below that branch. -/
example : ¬ ∀ x ∈ leafAddrs fig1.shape, [true, false] <+: x → [true, false, false] <+: x := by
  decide

/-- The root configurations `{f, c, d, e}` and `{a, b, c, h}` of Figure 3, from realizations in
which only `f`, respectively only `h`, coalesces below the root. -/
def cfgF : RootConfig fig3 :=
  ⟨{[false, false], [false, true], [true, false], [true, true]},
    ⟨.ofPrefix (fun u => match u.1 with
      | [false, false] => [false, false]
      | _ => []) (by decide) (by decide), by decide⟩⟩

def cfgH : RootConfig fig3 :=
  ⟨{[false, false, false], [false, false, true], [false, true], [true]},
    ⟨.ofPrefix (fun u => match u.1 with
      | [true] => [true]
      | _ => []) (by decide) (by decide), by decide⟩⟩

/-- A join in the lattice of Figure 3: `{f, c, d, e} ⊔ {a, b, c, h} = {f, c, h}`. -/
example : (cfgF ⊔ cfgH).1 = {[false, false], [false, true], [true]} := by
  rw [RootConfig.coe_sup]
  ext x
  simp only [mem_cutOf, mem_addrSet_sup, mem_addrSet_lowerSetOf, cfgF, cfgH]
  constructor
  · rintro ⟨hx, h⟩
    revert x
    decide
  · intro h
    have hx : x ∈ nodes fig3 := by revert h x; decide
    exact ⟨hx, by revert h hx x; decide⟩

/-- The three maximal chains of Figure 3 (Lappo and Rosenberg, Section 5), counted through its
labeled histories `f, g, h`, `f, h, g` and `h, f, g`, each followed by the root. -/
example : Nat.card (Flag (RootConfig fig3)) = 3 := by
  let f : InternalNode fig3 := ⟨[false, false], by decide⟩
  let g : InternalNode fig3 := ⟨[false], by decide⟩
  let h : InternalNode fig3 := ⟨[true], by decide⟩
  let r : InternalNode fig3 := ⟨[], by decide⟩
  have hL : labeledHistories fig3 = ↑({[f, g, h, r], [f, h, g, r], [h, f, g, r]} :
      Finset (List (InternalNode fig3))) := by
    ext m
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hm
      have hperm : m ∈ [f, g, h, r].permutations' := by
        refine List.mem_permutations'.2 (List.perm_of_nodup_nodup_toFinset_eq hm.1 (by decide) ?_)
        ext u
        simp only [List.mem_toFinset, hm.2.1 u, true_iff]
        cases u with
        | mk p hp => revert p; decide
      revert hm
      revert m
      decide
    · rintro (rfl | rfl | rfl) <;> decide
  rw [Nat.card_congr ((RootConfig.flagEquivHassePaths _).trans
    (RootConfig.hassePathsEquivLabeledHistories _ _)), hL, Finset.coe_sort_coe,
    Nat.card_eq_finsetCard]
  decide

end DomainsTest.Biology.PopulationGenetics.AncestralConfigurationLattice
