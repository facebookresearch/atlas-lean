/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoas
public import CSLibExt.Algorithms.Lean.DataStructures.VanEmdeBoas
public import Mathlib.Logic.Equiv.Fin.Basic
-- Read the body of the summary invariant `VanEmdeBoas.Valid`, which its module does not expose.
import all CSLibExt.Algorithms.Lean.DataStructures.VanEmdeBoas

/-!
# Runs of recursive van Emde Boas trees with excluded minimum

`Runs op t x a calls` relates a membership, insertion, deletion or strict-successor query `op` at
key `x` on a `RecursiveVanEmdeBoas` tree `t` to its answer `a` and to the immediate child
invocations `calls` that it records. `Legal` gives the update preconditions, and `Correct` the
answer each query must return.

## Main definitions

* `Runs`: the runs of the four queries, one rule per case of the recursion.
* `Legal`: insertion takes an absent key and deletion a present key.
* `Correct`: when an answer is right for the represented set; an updated tree must also be valid.

## Main statements

* `recursiveTreeWithExcludedMinimum`: keys split as `Fin.divNat` and `Fin.modNat`, every finite set
  of keys has a valid representation, every legal query on a valid tree has a run, and every such
  run is correct and records at most one immediate child invocation.

## Implementation notes

The proof is by induction on the depth. A valid node is unpacked once into valid children, the
summary invariant of the two-level `VanEmdeBoas` view, the bounds on cluster keys and the location
of the cached maximum; each rule of `Runs` is then checked against the represented sets, comparing
keys lexicographically by cluster index and position. Every finite set is reached from the empty
tree by insertions. The summary invariant `VanEmdeBoas.Valid` is a `public def` whose body its
module does not expose, so this module imports that module with `import all`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum

open Cslib.Algorithms.Lean.RecursiveVanEmdeBoas (universeSize)

abbrev Key (d : Nat) := Fin (universeSize d)

inductive Operation where
  | member | insert | delete | successor

inductive Answer (d : Nat) where
  | member (found : Bool)
  | updated (tree : RecursiveVanEmdeBoas d)
  | successor (key : Option (Key d))

inductive Destination where
  | cluster (index : Nat)
  | summary

def emptyAnswer {d : Nat} (op : Operation) (x : Key d) : Answer d :=
  match op with
  | .member => .member false
  | .insert => .updated (RecursiveVanEmdeBoas.singletonTree x)
  | .delete => .updated .empty
  | .successor => .successor none

def leafAnswer (op : Operation) (least greatest x : Fin 2) : Answer 0 :=
  match op with
  | .member => .member (x == least || x == greatest)
  | .insert => .updated (.leaf (min x least) (max x greatest))
  | .delete => .updated (if least = greatest then .empty else
      let y := if x = least then greatest else least
      .leaf y y)
  | .successor => .successor (if x < least then some least else
      if x < greatest then some greatest else none)

/-- If `x` is the cached minimum `least`, the key promoted to the new minimum: the least key `l`
of the summary's least cluster `h`, combined as `h * universeSize d + l`, or `none` when the
summary is empty; otherwise `x` itself. Only child extrema are read. -/
def deletionKey {d : Nat} (least : Key (d + 1)) (summary : RecursiveVanEmdeBoas d)
    (clusters : Key d → RecursiveVanEmdeBoas d) (x : Key (d + 1)) : Option (Key (d + 1)) :=
  if x = least then
    summary.min?.bind fun h => (clusters h).min?.map fun l => finProdFinEquiv (h, l)
  else some x

def finishDelete {d : Nat} (least greatest x y : Key (d + 1))
    (summary : RecursiveVanEmdeBoas d) (clusters : Key d → RecursiveVanEmdeBoas d) :
    RecursiveVanEmdeBoas (d + 1) :=
  let least' := if x = least then y else least
  let greatest' := if y = greatest then
    (summary.max?.bind fun h => (clusters h).max?.map fun l =>
      finProdFinEquiv (h, l)).getD least'
    else greatest
  .node least' greatest' summary clusters

def hasLarger {d : Nat} (t : RecursiveVanEmdeBoas d) (x : Key d) : Bool :=
  t.max?.any fun greatest => decide (x < greatest)

/-- `Runs op t x a calls`: running `op` (membership, insertion, deletion or strict successor) on `t`
at key `x` returns the answer `a`, and `calls` lists its immediate child invocations, into a cluster
or the summary, including trivial ones but not their descendants. Each recursive premise supplies
the result actually used by its parent. Creating an empty cluster's singleton and clearing a
singleton cluster are local. -/
inductive Runs : {d : Nat} → Operation → RecursiveVanEmdeBoas d → Key d → Answer d →
    List Destination → Prop where
  | empty {d : Nat} (op : Operation) (x : Key d) :
      Runs op .empty x (emptyAnswer op x) []
  | leaf (op : Operation) (least greatest x : Fin 2) :
      Runs op (.leaf least greatest) x (leafAnswer op least greatest x) []
  | memberMin {d : Nat} (least greatest : Key (d + 1))
      (summary : RecursiveVanEmdeBoas d) (clusters : Key d → RecursiveVanEmdeBoas d) :
      Runs .member (.node least greatest summary clusters) least (.member true) []
  | memberCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d} {b : Bool}
      {calls : List Destination}
      (different : x ≠ least)
      (child : Runs .member (clusters x.divNat) x.modNat (.member b) calls) :
      Runs .member (.node least greatest summary clusters) x (.member b)
        [.cluster x.divNat.val]
  | insertEmptyCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary summary' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (empty : clusters (max x least).divNat = .empty)
      (child : Runs .insert summary (max x least).divNat (.updated summary') calls) :
      Runs .insert (.node least greatest summary clusters) x
        (.updated (.node (min x least) (max x greatest) summary'
          (Function.update clusters (max x least).divNat
            (RecursiveVanEmdeBoas.singletonTree (max x least).modNat))))
        [.summary]
  | insertCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary cluster' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (nonempty : clusters (max x least).divNat ≠ .empty)
      (child : Runs .insert (clusters (max x least).divNat) (max x least).modNat
        (.updated cluster') calls) :
      Runs .insert (.node least greatest summary clusters) x
        (.updated (.node (min x least) (max x greatest) summary
          (Function.update clusters (max x least).divNat cluster')))
        [.cluster (max x least).divNat.val]
  | deleteSingleton {d : Nat} (t : RecursiveVanEmdeBoas d) (x : Key d)
      (extrema : t.min? = some x ∧ t.max? = some x) :
      Runs .delete t x (.updated .empty) []
  | deleteSingletonCluster {d : Nat} {least greatest x y : Key (d + 1)}
      {summary summary' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (multiple : least ≠ greatest) (promoted : deletionKey least summary clusters x = some y)
      (singletonCluster : (clusters y.divNat).min? = some y.modNat ∧
        (clusters y.divNat).max? = some y.modNat)
      (child : Runs .delete summary y.divNat (.updated summary') calls) :
      Runs .delete (.node least greatest summary clusters) x
        (.updated (finishDelete least greatest x y summary'
          (Function.update clusters y.divNat .empty))) [.summary]
  | deleteCluster {d : Nat} {least greatest x y : Key (d + 1)}
      {summary cluster' : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {calls : List Destination}
      (multiple : least ≠ greatest) (promoted : deletionKey least summary clusters x = some y)
      (notSingleton : ¬ ((clusters y.divNat).min? = some y.modNat ∧
        (clusters y.divNat).max? = some y.modNat))
      (child : Runs .delete (clusters y.divNat) y.modNat (.updated cluster') calls) :
      Runs .delete (.node least greatest summary clusters) x
        (.updated (finishDelete least greatest x y summary
          (Function.update clusters y.divNat cluster'))) [.cluster y.divNat.val]
  | successorMin {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      (below : x < least) :
      Runs .successor (.node least greatest summary clusters) x (.successor (some least)) []
  | successorCluster {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {out : Option (Key d)} {calls : List Destination}
      (above : least ≤ x) (larger : hasLarger (clusters x.divNat) x.modNat = true)
      (child : Runs .successor (clusters x.divNat) x.modNat (.successor out) calls) :
      Runs .successor (.node least greatest summary clusters) x
        (.successor (out.map fun l => finProdFinEquiv (x.divNat, l))) [.cluster x.divNat.val]
  | successorSummary {d : Nat} {least greatest x : Key (d + 1)}
      {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
      {out : Option (Key d)} {calls : List Destination}
      (above : least ≤ x) (noLarger : hasLarger (clusters x.divNat) x.modNat = false)
      (child : Runs .successor summary x.divNat (.successor out) calls) :
      Runs .successor (.node least greatest summary clusters) x
        (.successor (out.bind fun h => (clusters h).min?.map fun l => finProdFinEquiv (h, l)))
        [.summary]

/-- Standard update preconditions: insert an absent key and delete a present key. -/
def Legal {d : Nat} (op : Operation) (t : RecursiveVanEmdeBoas d) (x : Key d) : Prop :=
  match op with
  | .insert => x ∉ t.contents
  | .delete => x ∈ t.contents
  | _ => True

def Correct {d : Nat} (op : Operation) (t : RecursiveVanEmdeBoas d) (x : Key d)
    (a : Answer d) : Prop :=
  match op, a with
  | .member, .member b => (b = true ↔ x ∈ t.contents)
  | .insert, .updated t' => t'.Valid ∧ t'.contents = Insert.insert x t.contents
  | .delete, .updated t' => t'.Valid ∧ t'.contents = t.contents.erase x
  | .successor, .successor out =>
      (out = none ↔ ∀ y ∈ t.contents, y ≤ x) ∧
      (∀ y, out = some y ↔ y ∈ t.contents ∧ x < y ∧
        ∀ z ∈ t.contents, x < z → y ≤ z)
  | _, _ => False

/-! ### Represented sets and cached extrema -/

private theorem mem_contents_iff_member {d : Nat} {t : RecursiveVanEmdeBoas d} {x : Key d} :
    x ∈ t.contents ↔ t.member x = true := by
  simp [RecursiveVanEmdeBoas.contents]

private theorem notMem_contents_empty {d : Nat} (x : Key d) :
    x ∉ (RecursiveVanEmdeBoas.empty : RecursiveVanEmdeBoas d).contents := by
  simp [mem_contents_iff_member, RecursiveVanEmdeBoas.member]

private theorem contents_empty_eq {d : Nat} :
    (RecursiveVanEmdeBoas.empty : RecursiveVanEmdeBoas d).contents = ∅ := by
  ext x
  simp [notMem_contents_empty]

private theorem mem_contents_leaf {least greatest : Fin 2} {y : Key 0} :
    y ∈ (RecursiveVanEmdeBoas.leaf least greatest).contents ↔ y = least ∨ y = greatest := by
  rw [mem_contents_iff_member]
  exact Bool.or_eq_true_iff.trans (or_congr beq_iff_eq beq_iff_eq)

private theorem mem_contents_node {d : Nat} {least greatest y : Key (d + 1)}
    {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d} :
    y ∈ (RecursiveVanEmdeBoas.node least greatest summary clusters).contents ↔
      y = least ∨ y.modNat ∈ (clusters y.divNat).contents := by
  simp [mem_contents_iff_member, RecursiveVanEmdeBoas.member]

private theorem contents_eq_empty_iff {d : Nat} {t : RecursiveVanEmdeBoas d} :
    t.contents = ∅ ↔ t = .empty := by
  refine ⟨fun h => ?_, fun h => h ▸ contents_empty_eq⟩
  cases t with
  | empty => rfl
  | leaf least greatest =>
    have : least ∈ (RecursiveVanEmdeBoas.leaf least greatest).contents :=
      mem_contents_leaf.2 (Or.inl rfl)
    exact absurd (h ▸ this) (Finset.notMem_empty _)
  | node least greatest summary clusters =>
    have : least ∈ (RecursiveVanEmdeBoas.node least greatest summary clusters).contents :=
      mem_contents_node.2 (Or.inl rfl)
    exact absurd (h ▸ this) (Finset.notMem_empty _)

/-- A valid node: valid children, the summary invariant, cluster keys in `(least, greatest]`,
and `greatest` equal to `least` or stored in its cluster. -/
private theorem valid_node_iff {d : Nat} {least greatest : Key (d + 1)}
    {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d} :
    (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid ↔
      summary.Valid ∧ (∀ i, (clusters i).Valid) ∧
      (∀ i, i ∈ summary.contents ↔ (clusters i).contents.Nonempty) ∧
      (∀ x : Key (d + 1), x.modNat ∈ (clusters x.divNat).contents → least < x ∧ x ≤ greatest) ∧
      (greatest = least ∨ greatest.modNat ∈ (clusters greatest.divNat).contents) := by
  simp only [RecursiveVanEmdeBoas.Valid, VanEmdeBoas.Valid, mem_contents_iff_member,
    Finset.Nonempty]

private theorem min?_eq_some_iff_contents {d : Nat} {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) {m : Key d} :
    t.min? = some m ↔ m ∈ t.contents ∧ ∀ y ∈ t.contents, m ≤ y := by
  cases t with
  | empty => simp [RecursiveVanEmdeBoas.min?, notMem_contents_empty]
  | leaf least greatest =>
    have hlg : least ≤ greatest := hv
    constructor
    · intro h
      have hm : (least : Key 0) = m := Option.some.inj h
      subst hm
      refine ⟨mem_contents_leaf.2 (Or.inl rfl), fun y hy => ?_⟩
      rcases mem_contents_leaf.1 hy with rfl | rfl
      · exact le_rfl
      · exact hlg
    · rintro ⟨hm, hmin⟩
      have hlm : (least : Key 0) = m := by
        rcases mem_contents_leaf.1 hm with h | h
        · exact h.symm
        · exact le_antisymm (by rw [h]; exact hlg) (hmin least (mem_contents_leaf.2 (Or.inl rfl)))
      exact congrArg some hlm
  | node least greatest summary clusters =>
    obtain ⟨-, -, -, hR, -⟩ := valid_node_iff.1 hv
    simp only [RecursiveVanEmdeBoas.min?, Option.some.injEq, mem_contents_node]
    constructor
    · rintro rfl
      refine ⟨Or.inl rfl, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact le_rfl
      · exact (hR y hy).1.le
    · rintro ⟨hm | hm, hmin⟩
      · exact hm.symm
      · exact absurd (hmin least (Or.inl rfl)) (not_le.2 (hR m hm).1)

private theorem max?_eq_some_iff_contents {d : Nat} {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) {m : Key d} :
    t.max? = some m ↔ m ∈ t.contents ∧ ∀ y ∈ t.contents, y ≤ m := by
  cases t with
  | empty => simp [RecursiveVanEmdeBoas.max?, notMem_contents_empty]
  | leaf least greatest =>
    have hlg : least ≤ greatest := hv
    constructor
    · intro h
      have hm : (greatest : Key 0) = m := Option.some.inj h
      subst hm
      refine ⟨mem_contents_leaf.2 (Or.inr rfl), fun y hy => ?_⟩
      rcases mem_contents_leaf.1 hy with rfl | rfl
      · exact hlg
      · exact le_rfl
    · rintro ⟨hm, hmax⟩
      have hgm : (greatest : Key 0) = m := by
        rcases mem_contents_leaf.1 hm with h | h
        · exact le_antisymm (hmax greatest (mem_contents_leaf.2 (Or.inr rfl)))
            (by rw [h]; exact hlg)
        · exact h.symm
      exact congrArg some hgm
  | node least greatest summary clusters =>
    obtain ⟨-, -, -, hR, hG⟩ := valid_node_iff.1 hv
    have hlg : least ≤ greatest := by
      rcases hG with h | h
      · exact h.ge
      · exact (hR greatest h).1.le
    simp only [RecursiveVanEmdeBoas.max?, Option.some.injEq, mem_contents_node]
    constructor
    · rintro rfl
      refine ⟨hG, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact hlg
      · exact (hR y hy).2
    · rintro ⟨hm, hmax⟩
      refine le_antisymm (hmax greatest hG) ?_
      rcases hm with rfl | hm
      · exact hlg
      · exact (hR m hm).2

private theorem exists_min?_of_nonempty {d : Nat} {t : RecursiveVanEmdeBoas d}
    (h : t.contents.Nonempty) : ∃ m, t.min? = some m := by
  cases t with
  | empty =>
    obtain ⟨y, hy⟩ := h
    exact absurd hy (notMem_contents_empty y)
  | leaf least greatest => exact ⟨_, rfl⟩
  | node least greatest summary clusters => exact ⟨_, rfl⟩

private theorem exists_max?_of_nonempty {d : Nat} {t : RecursiveVanEmdeBoas d}
    (h : t.contents.Nonempty) : ∃ m, t.max? = some m := by
  cases t with
  | empty =>
    obtain ⟨y, hy⟩ := h
    exact absurd hy (notMem_contents_empty y)
  | leaf least greatest => exact ⟨_, rfl⟩
  | node least greatest summary clusters => exact ⟨_, rfl⟩

private theorem contents_eq_empty_of_max?_eq_none {d : Nat} {t : RecursiveVanEmdeBoas d}
    (h : t.max? = none) : t.contents = ∅ := by
  cases t with
  | empty => exact contents_empty_eq
  | leaf least greatest => simp [RecursiveVanEmdeBoas.max?] at h
  | node least greatest summary clusters => simp [RecursiveVanEmdeBoas.max?] at h

private theorem contents_eq_singleton {d : Nat} {t : RecursiveVanEmdeBoas d} (hv : t.Valid)
    {x : Key d} (hmin : t.min? = some x) (hmax : t.max? = some x) : t.contents = {x} := by
  obtain ⟨hx, hlo⟩ := (min?_eq_some_iff_contents hv).1 hmin
  obtain ⟨-, hhi⟩ := (max?_eq_some_iff_contents hv).1 hmax
  ext y
  rw [Finset.mem_singleton]
  exact ⟨fun hy => le_antisymm (hhi y hy) (hlo y hy), fun h => h ▸ hx⟩

private theorem erase_nonempty_of_not_singleton {d : Nat} {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) {j : Key d} (hj : j ∈ t.contents)
    (hns : ¬(t.min? = some j ∧ t.max? = some j)) : (t.contents.erase j).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hall : ∀ z ∈ t.contents, z = j := fun z hz => by
    by_contra hzj
    have : z ∈ t.contents.erase j := Finset.mem_erase.2 ⟨hzj, hz⟩
    simp [hempty] at this
  exact hns ⟨(min?_eq_some_iff_contents hv).2 ⟨hj, fun z hz => (hall z hz).ge⟩,
    (max?_eq_some_iff_contents hv).2 ⟨hj, fun z hz => (hall z hz).le⟩⟩

/-! ### Coordinates of keys -/

private theorem val_eq_divNat_mul_add_modNat {d : Nat} (x : Key (d + 1)) :
    x.val = x.divNat.val * universeSize d + x.modNat.val :=
  (Nat.div_add_mod' _ _).symm

/-- The key in cluster `h` at position `l`, typed as a key of the next depth. -/
private def combine {d : Nat} (h l : Key d) : Key (d + 1) :=
  finProdFinEquiv (h, l)

private theorem divNat_combine {d : Nat} (h l : Key d) : (combine h l).divNat = h := by
  have := finProdFinEquiv.symm_apply_apply (h, l)
  rw [finProdFinEquiv_symm_apply] at this
  exact congrArg Prod.fst this

private theorem modNat_combine {d : Nat} (h l : Key d) : (combine h l).modNat = l := by
  have := finProdFinEquiv.symm_apply_apply (h, l)
  rw [finProdFinEquiv_symm_apply] at this
  exact congrArg Prod.snd this

private theorem combine_divNat_modNat {d : Nat} (x : Key (d + 1)) :
    combine x.divNat x.modNat = x := by
  have key : ∀ y : Fin (universeSize d * universeSize d),
      finProdFinEquiv (y.divNat, y.modNat) = y := fun y => by
    rw [← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply]
  exact key x

private theorem key_ext_iff {d : Nat} {x y : Key (d + 1)} :
    x = y ↔ x.divNat = y.divNat ∧ x.modNat = y.modNat := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [← combine_divNat_modNat x, ← combine_divNat_modNat y, h1, h2]

private theorem lex_lt_iff {u a b c e : Nat} (hb : b < u) (he : e < u) :
    a * u + b < c * u + e ↔ a < c ∨ (a = c ∧ b < e) := by
  constructor
  · intro h
    rcases lt_trichotomy a c with hac | rfl | hca
    · exact Or.inl hac
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hca)
      rw [Nat.succ_mul] at this
      omega
  · rintro (hac | ⟨rfl, hbe⟩)
    · have := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hac)
      rw [Nat.succ_mul] at this
      omega
    · omega

private theorem lt_iff_lex {d : Nat} {x y : Key (d + 1)} :
    x < y ↔ x.divNat < y.divNat ∨ (x.divNat = y.divNat ∧ x.modNat < y.modNat) := by
  simp only [Fin.lt_def, Fin.ext_iff]
  rw [val_eq_divNat_mul_add_modNat x, val_eq_divNat_mul_add_modNat y]
  exact lex_lt_iff x.modNat.isLt y.modNat.isLt

private theorem le_iff_lex {d : Nat} {x y : Key (d + 1)} :
    x ≤ y ↔ x.divNat < y.divNat ∨ (x.divNat = y.divNat ∧ x.modNat ≤ y.modNat) := by
  constructor
  · intro h
    rcases h.lt_or_eq with h | rfl
    · rcases lt_iff_lex.1 h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2.le⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact (lt_iff_lex.2 (Or.inl h)).le
    · rcases h2.lt_or_eq with h2 | h2
      · exact (lt_iff_lex.2 (Or.inr ⟨h1, h2⟩)).le
      · exact (key_ext_iff.2 ⟨h1, h2⟩).le

/-! ### Strict successors -/

private theorem succ_spec_some {α : Type*} [LinearOrder α] {s : Finset α} {x y : α}
    (hy : y ∈ s) (hxy : x < y) (hleast : ∀ z ∈ s, x < z → y ≤ z) :
    (some y = none ↔ ∀ w ∈ s, w ≤ x) ∧
      ∀ w, some y = some w ↔ w ∈ s ∧ x < w ∧ ∀ z ∈ s, x < z → w ≤ z := by
  refine ⟨iff_of_false (Option.some_ne_none y) fun h => absurd (h y hy) (not_le.2 hxy),
    fun w => ⟨?_, fun ⟨hw, hxw, hwl⟩ => ?_⟩⟩
  · rintro ⟨⟩
    exact ⟨hy, hxy, hleast⟩
  · rw [le_antisymm (hleast w hw hxw) (hwl y hy hxy)]

private theorem succ_spec_none {α : Type*} [LinearOrder α] {s : Finset α} {x : α}
    (h : ∀ w ∈ s, w ≤ x) :
    ((none : Option α) = none ↔ ∀ w ∈ s, w ≤ x) ∧
      ∀ w, (none : Option α) = some w ↔ w ∈ s ∧ x < w ∧ ∀ z ∈ s, x < z → w ≤ z :=
  ⟨iff_of_true rfl h, fun w => iff_of_false (Option.some_ne_none w).symm
    fun ⟨hw, hxw, _⟩ => absurd (h w hw) (not_le.2 hxw)⟩

private theorem hasLarger_eq_true {d : Nat} {t : RecursiveVanEmdeBoas d} {x : Key d}
    (h : hasLarger t x = true) : ∃ g, t.max? = some g ∧ x < g := by
  unfold hasLarger at h
  cases hm : t.max? with
  | none => simp [hm] at h
  | some g => exact ⟨g, rfl, by simpa [hm] using h⟩

private theorem hasLarger_eq_false {d : Nat} {t : RecursiveVanEmdeBoas d} (hv : t.Valid)
    {x : Key d} (h : hasLarger t x = false) : ∀ y ∈ t.contents, y ≤ x := by
  intro y hy
  unfold hasLarger at h
  cases hm : t.max? with
  | none =>
    rw [contents_eq_empty_of_max?_eq_none hm] at hy
    exact absurd hy (Finset.notMem_empty y)
  | some g =>
    have hgx : ¬x < g := by simpa [hm] using h
    exact le_trans (((max?_eq_some_iff_contents hv).1 hm).2 y hy) (not_lt.1 hgx)

/-! ### Singletons and extrema read through the summary -/

private theorem singletonTree_valid {d : Nat} (x : Key d) :
    (RecursiveVanEmdeBoas.singletonTree x).Valid := by
  cases d with
  | zero => exact le_refl x
  | succ d =>
    refine valid_node_iff.2 ⟨trivial, fun _ => trivial, fun i => ?_, fun y hy => ?_, Or.inl rfl⟩
    · simp [notMem_contents_empty, Finset.Nonempty]
    · exact absurd hy (notMem_contents_empty _)

private theorem singletonTree_contents {d : Nat} (x : Key d) :
    (RecursiveVanEmdeBoas.singletonTree x).contents = {x} := by
  ext y
  rw [Finset.mem_singleton]
  cases d with
  | zero => exact mem_contents_leaf.trans or_self_iff
  | succ d =>
    change y ∈ (RecursiveVanEmdeBoas.node x x .empty fun _ => .empty).contents ↔ y = x
    simp [mem_contents_node, notMem_contents_empty]

/-- The least key stored in the clusters, found through the summary's minimum. -/
private def minKey {d : Nat} (summary : RecursiveVanEmdeBoas d)
    (clusters : Key d → RecursiveVanEmdeBoas d) : Option (Key (d + 1)) :=
  summary.min?.bind fun h => (clusters h).min?.map fun l => combine h l

/-- The greatest key stored in the clusters, found through the summary's maximum. -/
private def maxKey {d : Nat} (summary : RecursiveVanEmdeBoas d)
    (clusters : Key d → RecursiveVanEmdeBoas d) : Option (Key (d + 1)) :=
  summary.max?.bind fun h => (clusters h).max?.map fun l => combine h l

private theorem minKey_eq_some {d : Nat} {summary : RecursiveVanEmdeBoas d}
    {clusters : Key d → RecursiveVanEmdeBoas d} (hS : summary.Valid)
    (hC : ∀ i, (clusters i).Valid)
    (hSC : ∀ i, i ∈ summary.contents ↔ (clusters i).contents.Nonempty) {y : Key (d + 1)}
    (h : minKey summary clusters = some y) :
    y.modNat ∈ (clusters y.divNat).contents ∧
      ∀ z : Key (d + 1), z.modNat ∈ (clusters z.divNat).contents → y ≤ z := by
  unfold minKey at h
  cases hi : summary.min? with
  | none => simp [hi] at h
  | some i =>
    cases hl : (clusters i).min? with
    | none => simp [hi, hl] at h
    | some l =>
      simp only [hi, hl, Option.bind_some, Option.map_some] at h
      obtain rfl := Option.some.inj h
      obtain ⟨-, himin⟩ := (min?_eq_some_iff_contents hS).1 hi
      obtain ⟨hlC, hlmin⟩ := (min?_eq_some_iff_contents (hC i)).1 hl
      rw [divNat_combine, modNat_combine]
      refine ⟨hlC, fun z hz => ?_⟩
      rcases (himin _ ((hSC _).2 ⟨_, hz⟩)).lt_or_eq with hlt | heq
      · exact le_iff_lex.2 (Or.inl (by rwa [divNat_combine]))
      · refine le_iff_lex.2 (Or.inr ⟨by rw [divNat_combine, heq], ?_⟩)
        rw [modNat_combine]
        exact hlmin _ (by rw [heq]; exact hz)

private theorem exists_minKey {d : Nat} {summary : RecursiveVanEmdeBoas d}
    {clusters : Key d → RecursiveVanEmdeBoas d} (hS : summary.Valid)
    (hSC : ∀ i, i ∈ summary.contents ↔ (clusters i).contents.Nonempty) {z : Key (d + 1)}
    (hz : z.modNat ∈ (clusters z.divNat).contents) :
    ∃ y, minKey summary clusters = some y := by
  obtain ⟨i, hi⟩ := exists_min?_of_nonempty ⟨_, (hSC _).2 ⟨_, hz⟩⟩
  obtain ⟨l, hl⟩ :=
    exists_min?_of_nonempty ((hSC i).1 ((min?_eq_some_iff_contents hS).1 hi).1)
  exact ⟨combine i l, by simp only [minKey, hi, hl, Option.bind_some, Option.map_some]⟩

private theorem maxKey_eq_some {d : Nat} {summary : RecursiveVanEmdeBoas d}
    {clusters : Key d → RecursiveVanEmdeBoas d} (hS : summary.Valid)
    (hC : ∀ i, (clusters i).Valid)
    (hSC : ∀ i, i ∈ summary.contents ↔ (clusters i).contents.Nonempty) {y : Key (d + 1)}
    (h : maxKey summary clusters = some y) :
    y.modNat ∈ (clusters y.divNat).contents ∧
      ∀ z : Key (d + 1), z.modNat ∈ (clusters z.divNat).contents → z ≤ y := by
  unfold maxKey at h
  cases hi : summary.max? with
  | none => simp [hi] at h
  | some i =>
    cases hl : (clusters i).max? with
    | none => simp [hi, hl] at h
    | some l =>
      simp only [hi, hl, Option.bind_some, Option.map_some] at h
      obtain rfl := Option.some.inj h
      obtain ⟨-, himax⟩ := (max?_eq_some_iff_contents hS).1 hi
      obtain ⟨hlC, hlmax⟩ := (max?_eq_some_iff_contents (hC i)).1 hl
      rw [divNat_combine, modNat_combine]
      refine ⟨hlC, fun z hz => ?_⟩
      rcases (himax _ ((hSC _).2 ⟨_, hz⟩)).lt_or_eq with hlt | heq
      · exact le_iff_lex.2 (Or.inl (by rwa [divNat_combine]))
      · refine le_iff_lex.2 (Or.inr ⟨by rw [divNat_combine, heq], ?_⟩)
        rw [modNat_combine]
        exact hlmax _ (by rw [← heq]; exact hz)

private theorem maxKey_eq_none {d : Nat} {summary : RecursiveVanEmdeBoas d}
    {clusters : Key d → RecursiveVanEmdeBoas d} (hS : summary.Valid)
    (hSC : ∀ i, i ∈ summary.contents ↔ (clusters i).contents.Nonempty)
    (h : maxKey summary clusters = none) (z : Key (d + 1)) :
    z.modNat ∉ (clusters z.divNat).contents := by
  intro hz
  obtain ⟨i, hi⟩ := exists_max?_of_nonempty ⟨_, (hSC _).2 ⟨_, hz⟩⟩
  obtain ⟨l, hl⟩ :=
    exists_max?_of_nonempty ((hSC i).1 ((max?_eq_some_iff_contents hS).1 hi).1)
  simp [maxKey, hi, hl] at h

private theorem getD_maxKey {d : Nat} {summary : RecursiveVanEmdeBoas d}
    {clusters : Key d → RecursiveVanEmdeBoas d} (hS : summary.Valid)
    (hC : ∀ i, (clusters i).Valid)
    (hSC : ∀ i, i ∈ summary.contents ↔ (clusters i).contents.Nonempty) (k : Key (d + 1)) :
    (∀ z : Key (d + 1), z.modNat ∈ (clusters z.divNat).contents →
      z ≤ (maxKey summary clusters).getD k) ∧
    ((maxKey summary clusters).getD k = k ∨
      ((maxKey summary clusters).getD k).modNat ∈
        (clusters ((maxKey summary clusters).getD k).divNat).contents) := by
  cases hM : maxKey summary clusters with
  | none => exact ⟨fun z hz => absurd hz (maxKey_eq_none hS hSC hM z), Or.inl rfl⟩
  | some M =>
    obtain ⟨h1, h2⟩ := maxKey_eq_some hS hC hSC hM
    exact ⟨h2, Or.inr h1⟩

private theorem finishDelete_eq {d : Nat} (least greatest x y : Key (d + 1))
    (summary : RecursiveVanEmdeBoas d) (clusters : Key d → RecursiveVanEmdeBoas d) :
    finishDelete least greatest x y summary clusters =
      .node (if x = least then y else least)
        (if y = greatest then (maxKey summary clusters).getD (if x = least then y else least)
          else greatest) summary clusters :=
  rfl

/-! ### Induction on the depth -/

/-- Every legal query on a valid tree of depth `d` has a run, and every run is correct. -/
private def Good (d : Nat) : Prop :=
  ∀ (t : RecursiveVanEmdeBoas d) (op : Operation) (x : Key d), t.Valid → Legal op t x →
    (∃ (a : Answer d) (calls : List Destination), Runs op t x a calls) ∧
      ∀ (a : Answer d) (calls : List Destination), Runs op t x a calls → Correct op t x a

private theorem member_run_of_good {d : Nat} (ih : Good d) {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) (x : Key d) : ∃ b calls, Runs .member t x (.member b) calls := by
  obtain ⟨⟨a, calls, hrun⟩, hc⟩ := ih t .member x hv trivial
  cases a with
  | member b => exact ⟨b, calls, hrun⟩
  | updated _ => exact False.elim (hc _ _ hrun)
  | successor _ => exact False.elim (hc _ _ hrun)

private theorem successor_run_of_good {d : Nat} (ih : Good d) {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) (x : Key d) : ∃ out calls, Runs .successor t x (.successor out) calls := by
  obtain ⟨⟨a, calls, hrun⟩, hc⟩ := ih t .successor x hv trivial
  cases a with
  | successor out => exact ⟨out, calls, hrun⟩
  | member _ => exact False.elim (hc _ _ hrun)
  | updated _ => exact False.elim (hc _ _ hrun)

private theorem insert_run_of_good {d : Nat} (ih : Good d) {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) {x : Key d} (hx : x ∉ t.contents) :
    ∃ t' calls, Runs .insert t x (.updated t') calls := by
  obtain ⟨⟨a, calls, hrun⟩, hc⟩ := ih t .insert x hv hx
  cases a with
  | updated t' => exact ⟨t', calls, hrun⟩
  | member _ => exact False.elim (hc _ _ hrun)
  | successor _ => exact False.elim (hc _ _ hrun)

private theorem delete_run_of_good {d : Nat} (ih : Good d) {t : RecursiveVanEmdeBoas d}
    (hv : t.Valid) {x : Key d} (hx : x ∈ t.contents) :
    ∃ t' calls, Runs .delete t x (.updated t') calls := by
  obtain ⟨⟨a, calls, hrun⟩, hc⟩ := ih t .delete x hv hx
  cases a with
  | updated t' => exact ⟨t', calls, hrun⟩
  | member _ => exact False.elim (hc _ _ hrun)
  | successor _ => exact False.elim (hc _ _ hrun)

private theorem correct_delete_singleton {d : Nat} {t : RecursiveVanEmdeBoas d} (hv : t.Valid)
    {x : Key d} (h : t.min? = some x ∧ t.max? = some x) :
    Correct .delete t x (.updated .empty) := by
  refine ⟨trivial, ?_⟩
  rw [contents_eq_singleton hv h.1 h.2, Finset.erase_singleton, contents_empty_eq]

private theorem good_empty {d : Nat} (op : Operation) (x : Key d)
    (hl : Legal op (.empty : RecursiveVanEmdeBoas d) x) :
    (∃ (a : Answer d) (calls : List Destination), Runs op .empty x a calls) ∧
      ∀ (a : Answer d) (calls : List Destination), Runs op .empty x a calls →
        Correct op .empty x a := by
  refine ⟨⟨_, _, .empty op x⟩, fun a calls hrun => ?_⟩
  cases hrun with
  | empty =>
    cases op with
    | member => exact iff_of_false Bool.false_ne_true (notMem_contents_empty x)
    | insert =>
      refine ⟨singletonTree_valid x, ?_⟩
      rw [singletonTree_contents, contents_empty_eq]
      simp
    | delete => exact absurd hl (notMem_contents_empty x)
    | successor => exact succ_spec_none fun w hw => absurd hw (notMem_contents_empty w)
  | deleteSingleton _ _ extrema => simp [RecursiveVanEmdeBoas.min?] at extrema

private theorem leaf_insert_iff (least greatest x y : Fin 2) (hlg : least ≤ greatest)
    (hx : ¬(x = least ∨ x = greatest)) :
    (y = min x least ∨ y = max x greatest) ↔ (y = x ∨ y = least ∨ y = greatest) := by
  revert least greatest x y
  decide

private theorem leaf_delete_iff (least greatest x z : Fin 2) (hne : least ≠ greatest)
    (hx : x = least ∨ x = greatest) :
    (z = (if x = least then greatest else least) ∨
        z = (if x = least then greatest else least)) ↔
      z ≠ x ∧ (z = least ∨ z = greatest) := by
  revert least greatest x z
  decide

private theorem correct_leafAnswer {least greatest : Fin 2} (hlg : least ≤ greatest)
    (op : Operation) (x : Key 0) (hl : Legal op (.leaf least greatest) x) :
    Correct op (.leaf least greatest) x (leafAnswer op least greatest x) := by
  cases op with
  | member =>
    exact (mem_contents_iff_member (t := RecursiveVanEmdeBoas.leaf least greatest) (x := x)).symm
  | insert =>
    have hx : ¬(x = least ∨ x = greatest) := fun h => hl (mem_contents_leaf.2 h)
    refine ⟨le_trans (min_le_left x least) (le_max_left x greatest), ?_⟩
    ext y
    rw [mem_contents_leaf, Finset.mem_insert, mem_contents_leaf]
    exact leaf_insert_iff least greatest x y hlg hx
  | delete =>
    have hx : x = least ∨ x = greatest := mem_contents_leaf.1 hl
    by_cases hne : least = greatest
    · subst hne
      have hxl : x = least := hx.elim id id
      have ha : leafAnswer .delete least least x = .updated .empty := by simp [leafAnswer]
      rw [ha]
      exact correct_delete_singleton (t := RecursiveVanEmdeBoas.leaf least least) hlg
        ⟨by subst hxl; rfl, by subst hxl; rfl⟩
    · simp only [leafAnswer, ite_eq_right hne]
      refine ⟨le_rfl, ?_⟩
      ext z
      rw [mem_contents_leaf, Finset.mem_erase, mem_contents_leaf]
      exact leaf_delete_iff least greatest x z hne hx
  | successor =>
    simp only [leafAnswer]
    split_ifs with h1 h2
    · refine succ_spec_some (mem_contents_leaf.2 (Or.inl rfl)) h1 fun z hz _ => ?_
      rcases mem_contents_leaf.1 hz with rfl | rfl
      · exact le_rfl
      · exact hlg
    · refine succ_spec_some (mem_contents_leaf.2 (Or.inr rfl)) h2 fun z hz hxz => ?_
      rcases mem_contents_leaf.1 hz with rfl | rfl
      · exact absurd hxz h1
      · exact le_rfl
    · refine succ_spec_none fun z hz => ?_
      rcases mem_contents_leaf.1 hz with rfl | rfl
      · exact not_lt.1 h1
      · exact not_lt.1 h2

private theorem good_leaf (least greatest : Fin 2)
    (hv : (RecursiveVanEmdeBoas.leaf least greatest).Valid) (op : Operation) (x : Key 0)
    (hl : Legal op (.leaf least greatest) x) :
    (∃ (a : Answer 0) (calls : List Destination), Runs op (.leaf least greatest) x a calls) ∧
      ∀ (a : Answer 0) (calls : List Destination), Runs op (.leaf least greatest) x a calls →
        Correct op (.leaf least greatest) x a := by
  refine ⟨⟨_, _, .leaf op least greatest x⟩, fun a calls hrun => ?_⟩
  cases hrun with
  | leaf => exact correct_leafAnswer hv op x hl
  | deleteSingleton _ _ extrema => exact correct_delete_singleton hv extrema

private theorem good_zero : Good 0 := by
  intro t op x hv hl
  cases t with
  | empty => exact good_empty op x hl
  | leaf least greatest => exact good_leaf least greatest hv op x hl

private theorem good_node_member {d : Nat} (ih : Good d) {least greatest : Key (d + 1)}
    {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
    (hv : (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid) (x : Key (d + 1)) :
    (∃ (a : Answer (d + 1)) (calls : List Destination),
      Runs .member (.node least greatest summary clusters) x a calls) ∧
      ∀ (a : Answer (d + 1)) (calls : List Destination),
        Runs .member (.node least greatest summary clusters) x a calls →
          Correct .member (.node least greatest summary clusters) x a := by
  obtain ⟨-, hC, -, -, -⟩ := valid_node_iff.1 hv
  refine ⟨?_, fun a calls hrun => ?_⟩
  · by_cases hx : x = least
    · subst hx
      exact ⟨_, _, .memberMin _ _ _ _⟩
    · obtain ⟨b, calls, hrun⟩ := member_run_of_good ih (hC x.divNat) x.modNat
      exact ⟨_, _, .memberCluster hx hrun⟩
  · cases hrun with
    | memberMin => exact iff_of_true rfl (mem_contents_node.2 (Or.inl rfl))
    | memberCluster hne hchild =>
      exact Iff.trans ((ih _ .member _ (hC _) trivial).2 _ _ hchild)
        (mem_contents_node.trans (or_iff_right hne)).symm

private theorem good_node_successor {d : Nat} (ih : Good d) {least greatest : Key (d + 1)}
    {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
    (hv : (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid) (x : Key (d + 1)) :
    (∃ (a : Answer (d + 1)) (calls : List Destination),
      Runs .successor (.node least greatest summary clusters) x a calls) ∧
      ∀ (a : Answer (d + 1)) (calls : List Destination),
        Runs .successor (.node least greatest summary clusters) x a calls →
          Correct .successor (.node least greatest summary clusters) x a := by
  obtain ⟨hS, hC, hSC, -, -⟩ := valid_node_iff.1 hv
  obtain ⟨hlmem, hlmin⟩ := (min?_eq_some_iff_contents hv).1 rfl
  refine ⟨?_, fun a calls hrun => ?_⟩
  · by_cases hxl : x < least
    · exact ⟨_, _, .successorMin hxl⟩
    · cases hL : hasLarger (clusters x.divNat) x.modNat
      · obtain ⟨out, calls, hrun⟩ := successor_run_of_good ih hS x.divNat
        exact ⟨_, _, .successorSummary (not_lt.1 hxl) hL hrun⟩
      · obtain ⟨out, calls, hrun⟩ := successor_run_of_good ih (hC x.divNat) x.modNat
        exact ⟨_, _, .successorCluster (not_lt.1 hxl) hL hrun⟩
  · cases hrun with
    | successorMin hlt => exact succ_spec_some hlmem hlt fun z hz _ => hlmin z hz
    | @successorCluster _ _ _ _ _ _ out _ hle hL hchild =>
      obtain ⟨g, hg, hjg⟩ := hasLarger_eq_true hL
      obtain ⟨hnone, hsome⟩ := (ih _ .successor _ (hC _) trivial).2 _ _ hchild
      cases out with
      | none =>
        exact absurd (hnone.1 rfl g ((max?_eq_some_iff_contents (hC _)).1 hg).1)
          (not_le.2 hjg)
      | some l =>
        obtain ⟨hl, hjl, hll⟩ := (hsome l).1 rfl
        refine succ_spec_some (y := combine x.divNat l)
          (mem_contents_node.2 (Or.inr ?_)) ?_ fun z hz hxz => ?_
        · rwa [divNat_combine, modNat_combine]
        · exact lt_iff_lex.2
            (Or.inr ⟨(divNat_combine _ _).symm, by rwa [modNat_combine]⟩)
        · rcases mem_contents_node.1 hz with rfl | hz
          · exact absurd hxz (not_lt.2 hle)
          · rcases lt_iff_lex.1 hxz with h | ⟨h1, h2⟩
            · exact le_iff_lex.2 (Or.inl (by rwa [divNat_combine]))
            · refine le_iff_lex.2 (Or.inr ⟨by rw [divNat_combine, h1], ?_⟩)
              rw [modNat_combine]
              exact hll _ (by rw [h1]; exact hz) h2
    | @successorSummary _ _ _ _ _ _ out _ hle hL hchild =>
      have hsmall := hasLarger_eq_false (hC _) hL
      obtain ⟨hnone, hsome⟩ := (ih _ .successor _ hS trivial).2 _ _ hchild
      cases out with
      | none =>
        refine succ_spec_none fun w hw => ?_
        rcases mem_contents_node.1 hw with rfl | hw
        · exact hle
        · rcases (hnone.1 rfl _ ((hSC _).2 ⟨_, hw⟩)).lt_or_eq with h | h
          · exact le_iff_lex.2 (Or.inl h)
          · exact le_iff_lex.2 (Or.inr ⟨h, hsmall _ (by rw [← h]; exact hw)⟩)
      | some k =>
        obtain ⟨hk, hik, hkl⟩ := (hsome k).1 rfl
        obtain ⟨l, hl⟩ := exists_min?_of_nonempty ((hSC k).1 hk)
        obtain ⟨hlC, hlmin'⟩ := (min?_eq_some_iff_contents (hC k)).1 hl
        simp only [Option.bind_some, hl]
        refine succ_spec_some (y := combine k l)
          (mem_contents_node.2 (Or.inr ?_)) ?_ fun z hz hxz => ?_
        · rwa [divNat_combine, modNat_combine]
        · exact lt_iff_lex.2 (Or.inl (by rwa [divNat_combine]))
        · rcases mem_contents_node.1 hz with rfl | hz
          · exact absurd hxz (not_lt.2 hle)
          · rcases lt_iff_lex.1 hxz with h1 | ⟨h1, h2⟩
            · rcases (hkl _ ((hSC _).2 ⟨_, hz⟩) h1).lt_or_eq with h3 | h3
              · exact le_iff_lex.2 (Or.inl (by rwa [divNat_combine]))
              · refine le_iff_lex.2 (Or.inr ⟨by rw [divNat_combine, h3], ?_⟩)
                rw [modNat_combine]
                exact hlmin' _ (by rw [h3]; exact hz)
            · exact absurd (hsmall _ (by rw [h1]; exact hz)) (not_le.2 h2)

/-- Validity and contents of the node built by an insertion, from the new summary and clusters:
the clusters gain exactly `max x least`, the key that is not cached as the new minimum. -/
private theorem insert_correct_of {d : Nat} {least greatest x : Key (d + 1)}
    {summary summary' : RecursiveVanEmdeBoas d}
    {clusters clusters' : Key d → RecursiveVanEmdeBoas d}
    (hv : (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid)
    (hx : x ∉ (RecursiveVanEmdeBoas.node least greatest summary clusters).contents)
    (hS' : summary'.Valid) (hC' : ∀ i, (clusters' i).Valid)
    (hSC' : ∀ i, i ∈ summary'.contents ↔ (clusters' i).contents.Nonempty)
    (hmem : ∀ z : Key (d + 1), z.modNat ∈ (clusters' z.divNat).contents ↔
      z = max x least ∨ z.modNat ∈ (clusters z.divNat).contents) :
    Correct .insert (.node least greatest summary clusters) x
      (.updated (.node (min x least) (max x greatest) summary' clusters')) := by
  obtain ⟨-, -, -, hR, hG⟩ := valid_node_iff.1 hv
  rw [mem_contents_node, not_or] at hx
  obtain ⟨hxl, hxR⟩ := hx
  have hlg : least ≤ greatest := by
    rcases hG with h | h
    · exact h.ge
    · exact (hR greatest h).1.le
  have hxg : x ≠ greatest := by
    rintro rfl
    exact hG.elim hxl hxR
  refine ⟨valid_node_iff.2 ⟨hS', hC', hSC', fun z hz => ?_, Or.inr ((hmem _).2 ?_)⟩, ?_⟩
  · rcases (hmem z).1 hz with rfl | hz
    · exact ⟨min_lt_max.2 hxl, max_le_max le_rfl hlg⟩
    · obtain ⟨h1, h2⟩ := hR z hz
      exact ⟨lt_of_le_of_lt (min_le_right x least) h1, le_trans h2 (le_max_right x greatest)⟩
  · rcases lt_or_gt_of_ne hxg with hlt | hgt
    · rw [max_eq_right hlt.le]
      rcases hG with h | h
      · exact Or.inl (h.trans (max_eq_right (h ▸ hlt).le).symm)
      · exact Or.inr h
    · left
      rw [max_eq_left hgt.le, max_eq_left (lt_of_le_of_lt hlg hgt).le]
  · ext z
    rw [mem_contents_node, Finset.mem_insert, mem_contents_node, hmem]
    rcases le_total x least with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      tauto

private theorem good_node_insert {d : Nat} (ih : Good d) {least greatest : Key (d + 1)}
    {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
    (hv : (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid) {x : Key (d + 1)}
    (hx : x ∉ (RecursiveVanEmdeBoas.node least greatest summary clusters).contents) :
    (∃ (a : Answer (d + 1)) (calls : List Destination),
      Runs .insert (.node least greatest summary clusters) x a calls) ∧
      ∀ (a : Answer (d + 1)) (calls : List Destination),
        Runs .insert (.node least greatest summary clusters) x a calls →
          Correct .insert (.node least greatest summary clusters) x a := by
  obtain ⟨hS, hC, hSC, hR, -⟩ := valid_node_iff.1 hv
  have hfresh : (max x least).modNat ∉ (clusters (max x least).divNat).contents := by
    rcases max_choice x least with h | h <;> rw [h]
    · exact fun h' => hx (mem_contents_node.2 (Or.inr h'))
    · exact fun h' => lt_irrefl _ (hR least h').1
  have hsum : clusters (max x least).divNat = .empty →
      (max x least).divNat ∉ summary.contents := by
    intro hE hi
    obtain ⟨l, hl⟩ := (hSC _).1 hi
    rw [hE] at hl
    exact notMem_contents_empty l hl
  refine ⟨?_, fun a calls hrun => ?_⟩
  · by_cases hE : clusters (max x least).divNat = .empty
    · obtain ⟨summary', calls, hrun⟩ := insert_run_of_good ih hS (hsum hE)
      exact ⟨_, _, .insertEmptyCluster hE hrun⟩
    · obtain ⟨cluster', calls, hrun⟩ := insert_run_of_good ih (hC _) hfresh
      exact ⟨_, _, .insertCluster hE hrun⟩
  · cases hrun with
    | insertEmptyCluster hE hchild =>
      obtain ⟨hS', hcont⟩ := (ih _ .insert _ hS (hsum hE)).2 _ _ hchild
      refine insert_correct_of hv hx hS' (fun i => ?_) (fun i => ?_) (fun z => ?_)
      · by_cases hi : i = (max x least).divNat
        · rw [hi, Function.update_self]
          exact singletonTree_valid _
        · rw [Function.update_of_ne hi]
          exact hC i
      · rw [hcont, Finset.mem_insert]
        by_cases hi : i = (max x least).divNat
        · rw [hi, Function.update_self, singletonTree_contents]
          exact iff_of_true (Or.inl rfl) (Finset.singleton_nonempty _)
        · rw [Function.update_of_ne hi, or_iff_right hi]
          exact hSC i
      · by_cases hz : z.divNat = (max x least).divNat
        · rw [hz, Function.update_self, singletonTree_contents, Finset.mem_singleton, hE,
            key_ext_iff]
          simp [hz, notMem_contents_empty]
        · rw [Function.update_of_ne hz, key_ext_iff]
          simp [hz]
    | insertCluster hNE hchild =>
      obtain ⟨hc', hcont⟩ := (ih _ .insert _ (hC _) hfresh).2 _ _ hchild
      refine insert_correct_of hv hx hS (fun i => ?_) (fun i => ?_) (fun z => ?_)
      · by_cases hi : i = (max x least).divNat
        · rw [hi, Function.update_self]
          exact hc'
        · rw [Function.update_of_ne hi]
          exact hC i
      · by_cases hi : i = (max x least).divNat
        · rw [hi, Function.update_self, hcont]
          refine iff_of_true ?_ (Finset.insert_nonempty _ _)
          rw [hSC]
          exact Finset.nonempty_iff_ne_empty.2 fun h => hNE (contents_eq_empty_iff.1 h)
        · rw [Function.update_of_ne hi]
          exact hSC i
      · by_cases hz : z.divNat = (max x least).divNat
        · rw [hz, Function.update_self, hcont, Finset.mem_insert, key_ext_iff]
          simp [hz]
        · rw [Function.update_of_ne hz, key_ext_iff]
          simp [hz]

/-- Validity and contents of the node with extrema `least'` and `greatest'` built by a deletion
of `x`, from the new summary and clusters and the bounds and represented set it must have. -/
private theorem correct_delete_node {d : Nat} {least greatest x least' greatest' : Key (d + 1)}
    {summary summary' : RecursiveVanEmdeBoas d}
    {clusters clusters' : Key d → RecursiveVanEmdeBoas d}
    (hS' : summary'.Valid) (hC' : ∀ i, (clusters' i).Valid)
    (hSC' : ∀ i, i ∈ summary'.contents ↔ (clusters' i).contents.Nonempty)
    (hR' : ∀ z : Key (d + 1), z.modNat ∈ (clusters' z.divNat).contents →
      least' < z ∧ z ≤ greatest')
    (hG' : greatest' = least' ∨ greatest'.modNat ∈ (clusters' greatest'.divNat).contents)
    (hmem : ∀ z : Key (d + 1), (z = least' ∨ z.modNat ∈ (clusters' z.divNat).contents) ↔
      z ≠ x ∧ (z = least ∨ z.modNat ∈ (clusters z.divNat).contents)) :
    Correct .delete (.node least greatest summary clusters) x
      (.updated (.node least' greatest' summary' clusters')) := by
  refine ⟨valid_node_iff.2 ⟨hS', hC', hSC', hR', hG'⟩, ?_⟩
  ext z
  rw [mem_contents_node, Finset.mem_erase, mem_contents_node]
  exact hmem z

/-- Validity and contents of the node built by a deletion, from the new summary and clusters:
the clusters lose exactly `y`, the deleted key or, when the minimum is deleted, the promoted
least cluster key. -/
private theorem delete_correct_of {d : Nat} {least greatest x y : Key (d + 1)}
    {summary summary' : RecursiveVanEmdeBoas d}
    {clusters clusters' : Key d → RecursiveVanEmdeBoas d}
    (hv : (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid)
    (hne : least ≠ greatest) (hy : y.modNat ∈ (clusters y.divNat).contents)
    (hymin : x = least → ∀ z : Key (d + 1), z.modNat ∈ (clusters z.divNat).contents → y ≤ z)
    (hyx : x ≠ least → y = x)
    (hS' : summary'.Valid) (hC' : ∀ i, (clusters' i).Valid)
    (hSC' : ∀ i, i ∈ summary'.contents ↔ (clusters' i).contents.Nonempty)
    (hmem : ∀ z : Key (d + 1), z.modNat ∈ (clusters' z.divNat).contents ↔
      z ≠ y ∧ z.modNat ∈ (clusters z.divNat).contents) :
    Correct .delete (.node least greatest summary clusters) x
      (.updated (finishDelete least greatest x y summary' clusters')) := by
  obtain ⟨-, -, -, hR, hG⟩ := valid_node_iff.1 hv
  have hgR := hG.resolve_left (Ne.symm hne)
  have hlR : least.modNat ∉ (clusters least.divNat).contents :=
    fun h => lt_irrefl _ (hR _ h).1
  rw [finishDelete_eq]
  refine correct_delete_node hS' hC' hSC' (fun z hz => ⟨?_, ?_⟩) ?_ fun z => ?_
  · obtain ⟨hzy, hz⟩ := (hmem z).1 hz
    by_cases hxl : x = least
    · rw [ite_eq_left hxl]
      exact lt_of_le_of_ne (hymin hxl z hz) (Ne.symm hzy)
    · rw [ite_eq_right hxl]
      exact (hR z hz).1
  · by_cases hyg : y = greatest
    · rw [ite_eq_left hyg]
      exact (getD_maxKey hS' hC' hSC' _).1 z hz
    · rw [ite_eq_right hyg]
      exact (hR z ((hmem z).1 hz).2).2
  · by_cases hyg : y = greatest
    · rw [ite_eq_left hyg]
      exact (getD_maxKey hS' hC' hSC' _).2
    · rw [ite_eq_right hyg]
      exact Or.inr ((hmem _).2 ⟨fun h => hyg h.symm, hgR⟩)
  · rw [hmem]
    by_cases hxl : x = least
    · rw [ite_eq_left hxl]
      subst hxl
      constructor
      · rintro (rfl | ⟨-, hz⟩)
        · exact ⟨fun h => hlR (h ▸ hy), Or.inr hy⟩
        · exact ⟨fun h => hlR (h ▸ hz), Or.inr hz⟩
      · rintro ⟨hzx, rfl | hz⟩
        · exact absurd rfl hzx
        · by_cases hzy : z = y
          · exact Or.inl hzy
          · exact Or.inr ⟨hzy, hz⟩
    · rw [ite_eq_right hxl]
      obtain rfl := hyx hxl
      constructor
      · rintro (rfl | ⟨hzy, hz⟩)
        · exact ⟨Ne.symm hxl, Or.inl rfl⟩
        · exact ⟨hzy, Or.inr hz⟩
      · rintro ⟨hzx, rfl | hz⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzx, hz⟩

private theorem good_node_delete {d : Nat} (ih : Good d) {least greatest : Key (d + 1)}
    {summary : RecursiveVanEmdeBoas d} {clusters : Key d → RecursiveVanEmdeBoas d}
    (hv : (RecursiveVanEmdeBoas.node least greatest summary clusters).Valid) {x : Key (d + 1)}
    (hx : x ∈ (RecursiveVanEmdeBoas.node least greatest summary clusters).contents) :
    (∃ (a : Answer (d + 1)) (calls : List Destination),
      Runs .delete (.node least greatest summary clusters) x a calls) ∧
      ∀ (a : Answer (d + 1)) (calls : List Destination),
        Runs .delete (.node least greatest summary clusters) x a calls →
          Correct .delete (.node least greatest summary clusters) x a := by
  obtain ⟨hS, hC, hSC, hR, hG⟩ := valid_node_iff.1 hv
  have hkey : ∀ y, deletionKey least summary clusters x = some y →
      y.modNat ∈ (clusters y.divNat).contents ∧
        (x = least → ∀ z : Key (d + 1), z.modNat ∈ (clusters z.divNat).contents → y ≤ z) ∧
        (x ≠ least → y = x) := by
    intro y hy
    by_cases hxl : x = least
    · rw [deletionKey, ite_eq_left hxl] at hy
      obtain ⟨h1, h2⟩ := minKey_eq_some hS hC hSC hy
      exact ⟨h1, fun _ => h2, fun h => absurd hxl h⟩
    · rw [deletionKey, ite_eq_right hxl, Option.some.injEq] at hy
      subst hy
      exact ⟨(mem_contents_node.1 hx).resolve_left hxl, fun h => absurd h hxl, fun _ => rfl⟩
  refine ⟨?_, fun a calls hrun => ?_⟩
  · by_cases hlg : least = greatest
    · have hxl : x = least := by
        refine (mem_contents_node.1 hx).resolve_right fun h => ?_
        obtain ⟨h1, h2⟩ := hR x h
        exact (lt_of_lt_of_le h1 h2).ne hlg
      refine ⟨_, _, .deleteSingleton _ x ⟨?_, ?_⟩⟩
      · change some least = some x
        rw [hxl]
      · change some greatest = some x
        rw [hxl, hlg]
    · obtain ⟨y, hy⟩ : ∃ y, deletionKey least summary clusters x = some y := by
        by_cases hxl : x = least
        · rw [deletionKey, ite_eq_left hxl]
          exact exists_minKey hS hSC (hG.resolve_left (Ne.symm hlg))
        · exact ⟨x, by rw [deletionKey, ite_eq_right hxl]⟩
      have hyR := (hkey y hy).1
      by_cases hsing : (clusters y.divNat).min? = some y.modNat ∧
          (clusters y.divNat).max? = some y.modNat
      · obtain ⟨summary', calls, hrun⟩ := delete_run_of_good ih hS ((hSC _).2 ⟨_, hyR⟩)
        exact ⟨_, _, .deleteSingletonCluster hlg hy hsing hrun⟩
      · obtain ⟨cluster', calls, hrun⟩ := delete_run_of_good ih (hC _) hyR
        exact ⟨_, _, .deleteCluster hlg hy hsing hrun⟩
  · cases hrun with
    | deleteSingleton _ _ extrema => exact correct_delete_singleton hv extrema
    | @deleteSingletonCluster _ _ _ _ y _ _ _ _ hlg hy hsing hchild =>
      obtain ⟨hyR, hymin, hyx⟩ := hkey _ hy
      obtain ⟨hS', hcont⟩ := (ih _ .delete _ hS ((hSC _).2 ⟨_, hyR⟩)).2 _ _ hchild
      have hone := contents_eq_singleton (hC _) hsing.1 hsing.2
      refine delete_correct_of hv hlg hyR hymin hyx hS' (fun i => ?_) (fun i => ?_)
        (fun z => ?_)
      · by_cases hi : i = y.divNat
        · rw [hi, Function.update_self]
          trivial
        · rw [Function.update_of_ne hi]
          exact hC i
      · rw [hcont, Finset.mem_erase]
        by_cases hi : i = y.divNat
        · rw [hi, Function.update_self, contents_empty_eq]
          exact iff_of_false (fun h => h.1 rfl) Finset.not_nonempty_empty
        · rw [Function.update_of_ne hi, and_iff_right hi]
          exact hSC i
      · by_cases hz : z.divNat = y.divNat
        · rw [hz, Function.update_self, hone, Finset.mem_singleton]
          exact iff_of_false (notMem_contents_empty _)
            fun ⟨hzy, h⟩ => hzy (key_ext_iff.2 ⟨hz, h⟩)
        · rw [Function.update_of_ne hz]
          exact ⟨fun h => ⟨fun hzy => hz (by rw [hzy]), h⟩, fun h => h.2⟩
    | @deleteCluster _ _ _ _ y _ _ _ _ hlg hy hnsing hchild =>
      obtain ⟨hyR, hymin, hyx⟩ := hkey _ hy
      obtain ⟨hc', hcont⟩ := (ih _ .delete _ (hC _) hyR).2 _ _ hchild
      refine delete_correct_of hv hlg hyR hymin hyx hS (fun i => ?_) (fun i => ?_)
        (fun z => ?_)
      · by_cases hi : i = y.divNat
        · rw [hi, Function.update_self]
          exact hc'
        · rw [Function.update_of_ne hi]
          exact hC i
      · by_cases hi : i = y.divNat
        · rw [hi, Function.update_self, hcont]
          exact iff_of_true ((hSC _).2 ⟨_, hyR⟩)
            (erase_nonempty_of_not_singleton (hC _) hyR hnsing)
        · rw [Function.update_of_ne hi]
          exact hSC i
      · by_cases hz : z.divNat = y.divNat
        · rw [hz, Function.update_self, hcont, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun hzy => h1 (by rw [hzy]), h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun h => h1 (key_ext_iff.2 ⟨hz, h⟩), h2⟩
        · rw [Function.update_of_ne hz]
          exact ⟨fun h => ⟨fun hzy => hz (by rw [hzy]), h⟩, fun h => h.2⟩

private theorem good_succ {d : Nat} (ih : Good d) : Good (d + 1) := by
  intro t op x hv hl
  cases t with
  | empty => exact good_empty op x hl
  | node least greatest summary clusters =>
    cases op with
    | member => exact good_node_member ih hv x
    | insert => exact good_node_insert ih hv hl
    | delete => exact good_node_delete ih hv hl
    | successor => exact good_node_successor ih hv x

private theorem good (d : Nat) : Good d := by
  induction d with
  | zero => exact good_zero
  | succ d ih => exact good_succ ih

private theorem runs_length {d : Nat} {op : Operation} {t : RecursiveVanEmdeBoas d} {x : Key d}
    {a : Answer d} {calls : List Destination} (h : Runs op t x a calls) : calls.length ≤ 1 := by
  cases h <;> simp

-- The docstring is the wanted statement's, byte for byte; one of its lines exceeds 100 characters.
set_option linter.style.longLine false in
/-- **Recursive van Emde Boas trees with excluded minimum**, over `RecursiveVanEmdeBoas`. At depth
`d` the universe has size $2^{2^d}$ (`RecursiveVanEmdeBoas.universeSize_eq_pow`). Every subset has a
valid representation: depth zero uses cached extrema in $\mathrm{Fin}\,2$; a tree at depth $d+1$ is
empty or caches both extrema and keeps its minimum out of its depth-`d` clusters. The summary is a
depth-`d` tree representing exactly the nonempty cluster indices, via `VanEmdeBoas.Valid`.
Coordinates are `Fin.divNat` and `Fin.modNat`: for each key $x$ at depth $d+1$,
$x.\mathrm{val}$ equals $x.\mathrm{divNat}.\mathrm{val}\cdot\mathrm{universeSize}\,d+x.\mathrm{modNat}.\mathrm{val}$.

On a valid tree representing a set `S`, membership and strict successor admit a run for every query
`x`; insertion admits a run when $x\notin S$, and deletion when $x\in S$. Every such run returns the
correct answer: membership is true exactly when $x\in S$; strict successor returns the least element
of `S` strictly greater than `x`, or `none` if there is none. Insertion and deletion return valid
trees representing $S\cup\{x\}$ and $S\setminus\{x\}$, respectively. Each run records at most one
immediate child invocation, into a cluster or the summary, including trivial invocations but not
descendants. Creating a singleton in an empty cluster and clearing a singleton cluster are local
updates. This is not a running-time bound.

Sources: E. D. Demaine, “Lecture 4: Divide and Conquer: van Emde Boas Trees”, MIT 6.046J,
2015; T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
3rd edition, 2009, §20.3; P. van Emde Boas, R. Kaas and E. Zijlstra, “Design and Implementation
of an Efficient Priority Queue”, *Mathematical Systems Theory* 10, 1977. Demaine's Lecture 4, INSERT
lines 8–10 and DELETE lines 7–9, permits two calls, one of constant cost. It does not give the
one-call bound counting trivial calls for that pseudocode; that bound is specific to the
local-update rules of `Runs`. -/
theorem recursiveTreeWithExcludedMinimum :
    (∀ (d : Nat) (x : Key (d + 1)),
      x.val = x.divNat.val * universeSize d + x.modNat.val) ∧
    (∀ (d : Nat) (s : Finset (Key d)), ∃ t : RecursiveVanEmdeBoas d, t.Valid ∧ t.contents = s) ∧
    (∀ (d : Nat) (t : RecursiveVanEmdeBoas d) (op : Operation) (x : Key d), t.Valid → Legal op t x →
      (∃ (a : Answer d) (calls : List Destination), Runs op t x a calls) ∧
      ∀ (a : Answer d) (calls : List Destination), Runs op t x a calls →
        Correct op t x a ∧ calls.length ≤ 1) := by
  refine ⟨fun d x => val_eq_divNat_mul_add_modNat x, fun d s => ?_, fun d t op x hv hl => ?_⟩
  · induction s using Finset.induction_on with
    | empty => exact ⟨.empty, trivial, contents_empty_eq⟩
    | insert a s ha ih =>
      obtain ⟨t, hv, rfl⟩ := ih
      obtain ⟨t', calls, hrun⟩ := insert_run_of_good (good d) hv ha
      exact ⟨t', (good d t .insert a hv ha).2 _ _ hrun⟩
  · obtain ⟨hex, hcor⟩ := good d t op x hv hl
    exact ⟨hex, fun a calls hrun => ⟨hcor a calls hrun, runs_length hrun⟩⟩

end Cslib.Algorithms.Lean.VanEmdeBoas.ExcludedMinimum
