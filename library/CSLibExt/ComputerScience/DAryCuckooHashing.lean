/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DAryCuckooHashing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# d-ary cuckoo hashing and its hashing graph

`dAryCuckooHashing_specification`: for a finite key set `X` of `n` keys in any universe,
a nonempty finite slot table `Y` of `m` slots, load factor `c = n/m`, `d ≥ 2` hash
functions, a uniform product law `hashLaw` on the hash restrictions and `h` in its
support, the hashing graph is bipartite between keys and slots with the expected
adjacency; slot assignments are exactly the matchings saturating the keys; query and
deletion scan only candidate slots with bounded unit cost and, under a valid assignment
and slot array, find exactly the stored keys, while deletion sets exactly the slots
holding `k` to `none` and leaves every other slot unchanged, so when `k ∉ X` the table
is unchanged. The proof uses neither `keys_card`, `slots_card`, `load_factor`,
`independent_uniform` nor `sample`.

Sources: Fotakis, Pagh, Sanders and Spirakis, "Space Efficient Hash Tables with Worst
Case Constant Access Time", Theory of Computing Systems 38(2), 2005; Pagh and Rodler,
"Cuckoo Hashing", Journal of Algorithms 51(2), 2004; Bell and Frieze, "O(1) Insertion
for Random Walk d-ary Cuckoo Hashing up to the Load Threshold", FOCS 2024,
arXiv:2401.14394.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.DAryCuckooHashing

/-- Key-to-slot adjacency in the hashing graph. -/
private theorem hashingGraph_adj {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) (x : ↥X) (y : Y) :
    (hashingGraph X h).Adj (.inl x) (.inr y) ↔ ∃ i, h i x = y :=
  Iff.rfl

/-- Slot-to-key adjacency in the hashing graph. -/
private theorem hashingGraph_adj_symm {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) (y : Y) (x : ↥X) :
    (hashingGraph X h).Adj (.inr y) (.inl x) ↔ ∃ i, h i x = y :=
  Iff.rfl

/-- The hashing graph has no key-to-key edges. -/
private theorem hashingGraph_not_adj_left {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) (x x' : ↥X) :
    (hashingGraph X h).Adj (.inl x) (.inl x') ↔ False :=
  Iff.rfl

/-- The hashing graph has no slot-to-slot edges. -/
private theorem hashingGraph_not_adj_right {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) (y y' : Y) :
    (hashingGraph X h).Adj (.inr y) (.inr y') ↔ False :=
  Iff.rfl

/-- The hashing graph is bipartite between keys and slots. -/
private theorem hashingGraph_bipartite {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) :
    (hashingGraph X h).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    simp at h
  · rintro (x | y) (x' | y') hadj
    · exact ((hashingGraph_not_adj_left X h x x').mp hadj).elim
    · exact Or.inl ⟨⟨x, rfl⟩, ⟨y', rfl⟩⟩
    · exact Or.inr ⟨⟨y, rfl⟩, ⟨x', rfl⟩⟩
    · exact ((hashingGraph_not_adj_right X h y y').mp hadj).elim

/-- The subgraph matching each key to its assigned slot. -/
private def matchingOfAssignment {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) (a : ↥X → Y) (ha : IsAssignment X h a) :
    (hashingGraph X h).Subgraph where
  verts := Set.range Sum.inl ∪ Set.range fun x : ↥X => Sum.inr (a x)
  Adj := fun v w =>
    (∃ x, v = Sum.inl x ∧ w = Sum.inr (a x)) ∨
      ∃ x, w = Sum.inl x ∧ v = Sum.inr (a x)
  adj_sub := by
    intro v w hvw
    rcases hvw with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact (hashingGraph_adj X h x (a x)).mpr (ha.2 x)
    · exact (hashingGraph_adj_symm X h (a x) x).mpr (ha.2 x)
  edge_vert := by
    intro v w hvw
    rcases hvw with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact Set.mem_union_left _ ⟨x, rfl⟩
    · exact Set.mem_union_right _ ⟨x, rfl⟩
  symm := ⟨by
    intro v w hvw
    rcases hvw with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact Or.inr ⟨x, rfl, rfl⟩
    · exact Or.inl ⟨x, rfl, rfl⟩⟩

/-- The assignment subgraph is a matching. -/
private theorem isMatching_matchingOfAssignment {U Y : Type*} (X : Finset U)
    {d : ℕ} (h : Fin d → U → Y) (a : ↥X → Y) (ha : IsAssignment X h a) :
    (matchingOfAssignment X h a ha).IsMatching := by
  intro v hv
  rcases hv with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine ⟨Sum.inr (a x), Or.inl ⟨x, rfl, rfl⟩, ?_⟩
    intro w hw
    rcases hw with ⟨x', h1, h2⟩ | ⟨x', h1, h2⟩
    · simp only [Sum.inl.injEq] at h1
      subst h1
      exact h2
    · simp at h2
  · refine ⟨Sum.inl x, Or.inr ⟨x, rfl, rfl⟩, ?_⟩
    intro w hw
    rcases hw with ⟨x', h1, h2⟩ | ⟨x', h1, h2⟩
    · simp at h1
    · simp only [Sum.inr.injEq] at h2
      obtain rfl : x = x' := ha.1 h2
      exact h1

/-- A matching that contains the edge from each key `x` to its slot `a x` makes `a`
an assignment. -/
private theorem isAssignment_of_matching {U Y : Type*} (X : Finset U) {d : ℕ}
    (h : Fin d → U → Y) (a : ↥X → Y) (M : (hashingGraph X h).Subgraph)
    (hM : M.IsMatching) (hadj : ∀ x : ↥X, M.Adj (.inl x) (.inr (a x))) :
    IsAssignment X h a := by
  refine ⟨?_, ?_⟩
  · intro x x' heq
    have h1 := hadj x
    rw [heq] at h1
    have hmem : Sum.inr (a x') ∈ M.verts := M.edge_vert h1.symm
    rcases hM hmem with ⟨w, _, huniq⟩
    have e : (Sum.inl x : ↥X ⊕ Y) = Sum.inl x' :=
      (huniq _ h1.symm).trans (huniq _ (hadj x').symm).symm
    simpa using e
  · intro x
    exact (hashingGraph_adj X h x (a x)).mp (M.adj_sub (hadj x))

/-- The scan stops at the first slot holding the key. -/
private theorem scan_cons_of_eq {U Y : Type*} [DecidableEq U]
    (slots : Y → Option U) (k : U) (y : Y) (ys : List Y)
    (h : slots y = some k) : scan slots k (y :: ys) = (some y, 1) := by
  simp [scan, h]

/-- The scan skips slots that do not hold the key. -/
private theorem scan_cons_of_ne {U Y : Type*} [DecidableEq U]
    (slots : Y → Option U) (k : U) (y : Y) (ys : List Y)
    (h : slots y ≠ some k) : scan slots k (y :: ys) =
      ((scan slots k ys).1, (scan slots k ys).2 + 1) := by
  simp [scan, h]

/-- The scan examines at most one slot per list element. -/
private theorem scan_length_le {U Y : Type*} [DecidableEq U]
    (slots : Y → Option U) (k : U) (l : List Y) :
    (scan slots k l).2 ≤ l.length := by
  induction l with
  | nil => simp [scan]
  | cons y ys ih =>
      by_cases h : slots y = some k
      · rw [scan_cons_of_eq slots k y ys h]
        simp
      · rw [scan_cons_of_ne slots k y ys h]
        simpa using Nat.succ_le_succ ih

/-- The scan succeeds exactly on lists holding the key. -/
private theorem scan_isSome {U Y : Type*} [DecidableEq U]
    (slots : Y → Option U) (k : U) (l : List Y) :
    (scan slots k l).1.isSome ↔ ∃ y ∈ l, slots y = some k := by
  induction l with
  | nil => simp [scan]
  | cons y ys ih =>
      by_cases h : slots y = some k
      · rw [scan_cons_of_eq slots k y ys h]
        exact ⟨fun _ => ⟨y, List.mem_cons_self, h⟩, fun _ => rfl⟩
      · rw [scan_cons_of_ne slots k y ys h]
        change (scan slots k ys).1.isSome ↔ ∃ y' ∈ y :: ys, slots y' = some k
        rw [ih]
        constructor
        · rintro ⟨y', hy', e⟩
          exact ⟨y', List.mem_cons_of_mem y hy', e⟩
        · rintro ⟨y', hy', e⟩
          rw [List.mem_cons] at hy'
          rcases hy' with rfl | hy'
          · exact absurd e h
          · exact ⟨y', hy', e⟩

/-- The slot returned by the scan holds the key and was listed. -/
private theorem scan_found {U Y : Type*} [DecidableEq U]
    (slots : Y → Option U) (k : U) (l : List Y) (y₀ : Y)
    (hfound : (scan slots k l).1 = some y₀) :
    slots y₀ = some k ∧ y₀ ∈ l := by
  revert hfound
  induction l with
  | nil =>
      intro hfound
      simp [scan] at hfound
  | cons y ys ih =>
      intro hfound
      by_cases h : slots y = some k
      · rw [scan_cons_of_eq slots k y ys h] at hfound
        simp only [Option.some.injEq] at hfound
        subst hfound
        exact ⟨h, List.mem_cons_self⟩
      · rw [scan_cons_of_ne slots k y ys h] at hfound
        change (scan slots k ys).1 = some y₀ at hfound
        obtain ⟨hslot, hmem⟩ := ih hfound
        exact ⟨hslot, List.mem_cons_of_mem y hmem⟩

-- The proof uses neither `keys_card`, `slots_card`, `load_factor`,
-- `independent_uniform` nor `sample`.
set_option linter.unusedVariables false in
/-- **d-ary cuckoo hashing and its hashing graph.** For an arbitrary universe `U`, a finite set `X`
of `n` keys, a nonempty finite table `Y` of `m` slots, load factor `c = n/m`, and `d ≥ 2`,
the restrictions of the hash functions to `X` are sampled independently and uniformly
from all maps `↥X → Y`. The hypothesis `independent_uniform` specifies their product joint
law; `sample` requires the restriction of `h : Fin d → U → Y` to lie in its support.

The hashing graph is bipartite on the tagged copies of `X` and `Y`, with an edge from
`x` to `y` exactly when some `h i x = y`. Valid assignments are precisely matchings
saturating `X`; unused slots need not be matched. Query scans only candidate slots, and
deletion clears the found slot. Under `IsAssignment` and `Represents` together, these
operations find exactly the stored keys and remove exactly the queried key. Every query
examines at most `d` slots.

In the unit-cost RAM model, hash evaluation, slot read, key comparison and slot write
each have constant cost. The charged query cost is `d + 2 * examinations ≤ 3*d`;
deletion costs at most `4*d`, uniformly over all tables and keys, giving worst-case
`O(d)`. Candidate enumeration and scan administration also take constant work per
candidate; `Function.update` models one mutable slot write, not copying the table.

Only the stored key set must be finite; the ambient universe need not be. Nonemptiness
of `Y` ensures `m > 0` and a nonempty finite space of hash restrictions. Decidable equality
on keys and slots supplies the comparisons and slot update used by the operations.

Sources: Fotakis, Pagh, Sanders and Spirakis, "Space Efficient Hash Tables with Worst
Case Constant Access Time", Theory of Computing Systems 38(2), 2005; Pagh and Rodler,
"Cuckoo Hashing", Journal of Algorithms 51(2), 2004; Bell and Frieze, "O(1) Insertion
for Random Walk d-ary Cuckoo Hashing up to the Load Threshold", FOCS 2024,
arXiv:2401.14394. -/
public theorem dAryCuckooHashing_specification {U Y : Type*}
    [DecidableEq U] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (X : Finset U) (n m : ℕ) (keys_card : X.card = n) (slots_card : Fintype.card Y = m)
    (c : ℝ) (load_factor : c = (n : ℝ) / m) (d : ℕ) (arity : 2 ≤ d)
    (hashLaw : PMF (Fin d → ↥X → Y))
    (independent_uniform : ∀ f, hashLaw f =
      (Fintype.card (↥X → Y) : ℝ≥0∞)⁻¹ ^ d)
    (h : Fin d → U → Y) (sample : (fun i (x : ↥X) => h i x) ∈ hashLaw.support) :
    (hashingGraph X h).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (∀ (x : ↥X) (y : Y),
      (hashingGraph X h).Adj (.inl x) (.inr y) ↔ ∃ i, h i x = y) ∧
    ((∃ a : ↥X → Y, IsAssignment X h a) ↔
      ∃ M : (hashingGraph X h).Subgraph,
        M.IsMatching ∧ ∀ x : ↥X, Sum.inl x ∈ M.support) ∧
    (∀ a : ↥X → Y, IsAssignment X h a ↔
      ∃ M : (hashingGraph X h).Subgraph, M.IsMatching ∧
        ∀ x : ↥X, M.Adj (.inl x) (.inr (a x))) ∧
    (∀ (slots : Y → Option U) (k : U),
      (query h slots k).2 ≤ d ∧
      d + 2 * (query h slots k).2 ≤ 3 * d ∧
      (delete h slots k).2 ≤ 4 * d) ∧
    (∀ (a : ↥X → Y) (slots : Y → Option U),
      IsAssignment X h a → Represents X a slots → ∀ k : U,
        ((query h slots k).1.isSome ↔ k ∈ X) ∧
        ∀ y : Y, (delete h slots k).1 y =
          if slots y = some k then none else slots y) := by
  have hadj : ∀ (x : ↥X) (y : Y),
      (hashingGraph X h).Adj (.inl x) (.inr y) ↔ ∃ i, h i x = y :=
    fun x y => hashingGraph_adj X h x y
  have hmatch : ∀ a : ↥X → Y, IsAssignment X h a ↔
      ∃ M : (hashingGraph X h).Subgraph, M.IsMatching ∧
        ∀ x : ↥X, M.Adj (.inl x) (.inr (a x)) := by
    intro a
    constructor
    · intro ha
      exact ⟨matchingOfAssignment X h a ha,
        isMatching_matchingOfAssignment X h a ha, fun x => Or.inl ⟨x, rfl, rfl⟩⟩
    · rintro ⟨M, hM, hadjM⟩
      exact isAssignment_of_matching X h a M hM hadjM
  have hcost : ∀ (slots : Y → Option U) (k : U),
      (query h slots k).2 ≤ d ∧
      d + 2 * (query h slots k).2 ≤ 3 * d ∧
      (delete h slots k).2 ≤ 4 * d := by
    intro slots k
    have hle : (query h slots k).2 ≤ d := by
      have hscan := scan_length_le slots k (List.ofFn fun i => h i k)
      rw [List.length_ofFn] at hscan
      exact hscan
    refine ⟨hle, by omega, ?_⟩
    cases hq1 : (query h slots k).1 with
    | none =>
        have hdel : (delete h slots k).2 = d + 2 * (query h slots k).2 := by
          simp only [delete, hq1]
        rw [hdel]
        omega
    | some y₀ =>
        have hdel : (delete h slots k).2 = d + 2 * (query h slots k).2 + 1 := by
          simp only [delete, hq1]
        rw [hdel]
        omega
  have hcorrect : ∀ (a : ↥X → Y) (slots : Y → Option U),
      IsAssignment X h a → Represents X a slots → ∀ k : U,
        ((query h slots k).1.isSome ↔ k ∈ X) ∧
        ∀ y : Y, (delete h slots k).1 y =
          if slots y = some k then none else slots y := by
    intro a slots ha hreps k
    have hquery : (query h slots k).1.isSome ↔ k ∈ X := by
      change (scan slots k (List.ofFn fun i => h i k)).1.isSome ↔ k ∈ X
      rw [scan_isSome]
      constructor
      · rintro ⟨y, _, hslot⟩
        obtain ⟨x, hxk, _⟩ := (hreps y k).mp hslot
        have hxmem : (x : U) ∈ X := x.2
        rw [hxk] at hxmem
        exact hxmem
      · intro hk
        obtain ⟨x, hxk⟩ : ∃ x : ↥X, (x : U) = k := ⟨⟨k, hk⟩, rfl⟩
        obtain ⟨i, hi⟩ := ha.2 x
        refine ⟨a x, ?_, ?_⟩
        · rw [List.mem_ofFn]
          refine ⟨i, ?_⟩
          rw [← hxk]
          exact hi
        · apply (hreps (a x) k).mpr
          exact ⟨x, hxk, rfl⟩
    refine ⟨hquery, ?_⟩
    intro y
    cases hq1 : (query h slots k).1 with
    | none =>
        have hdel : (delete h slots k).1 = slots := by simp only [delete, hq1]
        rw [hdel]
        have hnotmem : k ∉ X := by
          intro hk
          have his := hquery.mpr hk
          rw [hq1] at his
          simp at his
        have hne : slots y ≠ some k := by
          intro hcon
          apply hnotmem
          obtain ⟨x, hxk, _⟩ := (hreps y k).mp hcon
          have hxmem : (x : U) ∈ X := x.2
          rw [hxk] at hxmem
          exact hxmem
        simp [hne]
    | some y₀ =>
        have hdel : (delete h slots k).1 = Function.update slots y₀ none := by
          simp only [delete, hq1]
        rw [hdel, Function.update_apply]
        obtain ⟨hslot0, _⟩ := scan_found slots k (List.ofFn fun i => h i k) y₀ hq1
        obtain ⟨x₀, hx0, hax0⟩ := (hreps y₀ k).mp hslot0
        have hkey : slots y = some k ↔ y = y₀ := by
          constructor
          · intro hcon
            obtain ⟨x, hxk, haxy⟩ := (hreps y k).mp hcon
            have hxeq : x = x₀ := Subtype.ext (hxk.trans hx0.symm)
            rw [hxeq] at haxy
            exact haxy.symm.trans hax0
          · intro heq
            rw [heq]
            exact hslot0
        simp only [hkey]
  refine ⟨hashingGraph_bipartite X h, hadj, ?_, hmatch, hcost, hcorrect⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨M, hM, hadjM⟩ := (hmatch a).mp ha
    exact ⟨M, hM, fun x => M.mem_support.mpr ⟨Sum.inr (a x), hadjM x⟩⟩
  · rintro ⟨M, hM, hsat⟩
    have hex : ∀ x : ↥X, ∃ y : Y, M.Adj (.inl x) (.inr y) := by
      intro x
      obtain ⟨w, hw⟩ := M.mem_support.mp (hsat x)
      cases w with
      | inl z =>
          exact ((hashingGraph_not_adj_left X h x z).mp (M.adj_sub hw)).elim
      | inr y => exact ⟨y, hw⟩
    choose a ha using hex
    exact ⟨a, isAssignment_of_matching X h a M hM ha⟩

end Cslib.Algorithms.Lean.DAryCuckooHashing
