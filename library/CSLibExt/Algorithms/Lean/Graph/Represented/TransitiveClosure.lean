/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.Refinement
import Mathlib.Tactic

/-!
# Work-list transitive closure for a finite edge list

This module computes reachability from a list of sources with a generic work
list. `relpowImpl` carries a list of states still to expand and a represented
set of states already seen; each step moves one frontier into the seen set,
keeps only that frontier's unseen successors, and stops early when a frontier
is empty. Bounded reachability is the primitive, and the full closure follows
because a finite edge list never needs more steps than it has edges, which
cycle removal in the graph library supplies.

The set operations and the successor function are parameters, so one
specification covers the list and `Std` tree instances below. Reflexive and
strict closures, tables keyed by edge source, and the identification of the
`Std` closure with what breadth-first and depth-first search find are all
membership statements. No running-time or complexity bound is proved, and the
`Std` successor function rebuilds its adjacency map from the edge list on
each call.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`, `vwalk_remove_cycleE`;
  theory `DFS`, `DFS_correct_1` and `DFS_correct_2`; theory `BFS_2`,
  `BFS_correct_1`)][abdulaziz2025graphtraversalafp], for the cycle removal behind the edge-count
  bound and for the represented searches the `Std` closure is identified with, through `Graph`,
  `DepthFirstSearch`, `BreadthFirstSearch` and `Refinement`.

The work-list shape follows Sternagel and Thiemann's `Transitive-Closure` entry in the Archive
of Formal Proofs (not read; unverified). That credit goes no further than the shape, and it
isn't presented as a verified citation. The bounded specification here assumes that the seen set
is closed up to its frontier, which is the situation the algorithm maintains, rather than
describing paths in a relation with edges into an arbitrary seen set removed. The generic
specification, the list and `Std` instances, the tables, and the identifications with the two
searches are proved in this development.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

section TransitiveClosure

variable {V : Type*} {r : V → V → Prop}

/-- Exactly `n` steps of a relation, built from the front so that the first
step is always visible. -/
inductive RelPow (r : V → V → Prop) : ℕ → V → V → Prop where
  | refl {a : V} : RelPow r 0 a a
  | cons {n : ℕ} {a b c : V} : r a b → RelPow r n b c → RelPow r (n + 1) a c

/-- Vertices reachable from a set in at most `n` steps. -/
def ReachWithin (r : V → V → Prop) (S : Set V) (n : ℕ) : Set V :=
  {b | ∃ a ∈ S, ∃ m ≤ n, RelPow r m a b}

/-- One-step successors of a set. -/
def succSet (r : V → V → Prop) (S : Set V) : Set V :=
  {b | ∃ a ∈ S, r a b}

/-- A chain of any exact length is a reflexive-transitive chain. -/
theorem RelPow.toReflTransGen {n : ℕ} {a b : V} (h : RelPow r n a b) :
    Relation.ReflTransGen r a b := by
  induction h with
  | refl => exact .refl
  | cons he _ ih => exact Relation.ReflTransGen.head he ih

/-- Appending one step at the end lengthens an exact chain by one. -/
theorem RelPow.snoc {n : ℕ} {a b c : V} (h : RelPow r n a b) (he : r b c) :
    RelPow r (n + 1) a c := by
  induction h with
  | refl => exact .cons he .refl
  | cons he' _ ih => exact .cons he' (ih he)

/-- Every reflexive-transitive chain has some exact length. -/
theorem exists_relPow_of_reflTransGen {a b : V}
    (h : Relation.ReflTransGen r a b) : ∃ n, RelPow r n a b := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ he ih =>
      obtain ⟨n, hchain⟩ := ih
      exact ⟨n + 1, hchain.snoc he⟩

/-- Reachability in at most zero steps is the source set itself. -/
theorem reachWithin_zero (S : Set V) : ReachWithin r S 0 = S := by
  ext b
  constructor
  · rintro ⟨a, ha, m, hm, hchain⟩
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst this
    cases hchain
    exact ha
  · intro hb
    exact ⟨b, hb, 0, le_rfl, .refl⟩

/-- Nothing is reachable from the empty source set. -/
theorem reachWithin_empty (n : ℕ) : ReachWithin r ∅ n = ∅ := by
  ext b
  simp [ReachWithin]

/-- Every source is reachable within any step bound. -/
theorem subset_reachWithin (S : Set V) (n : ℕ) : S ⊆ ReachWithin r S n :=
  fun _ hb => ⟨_, hb, 0, Nat.zero_le _, .refl⟩

/-- Enlarging the source set can only enlarge bounded reachability. -/
theorem reachWithin_mono_set {S T : Set V} (h : S ⊆ T) (n : ℕ) :
    ReachWithin r S n ⊆ ReachWithin r T n :=
  fun _ ⟨a, ha, m, hm, hchain⟩ => ⟨a, h ha, m, hm, hchain⟩

/-- Enlarging the step bound can only enlarge bounded reachability. -/
theorem reachWithin_mono_nat (S : Set V) {m n : ℕ} (h : m ≤ n) :
    ReachWithin r S m ⊆ ReachWithin r S n :=
  fun _ ⟨a, ha, k, hk, hchain⟩ => ⟨a, ha, k, le_trans hk h, hchain⟩

/-- Bounded reachability, one step at a time from the front: either a
vertex is a source, or it's reached from a successor of a source with
one fewer step to spend. -/
theorem reachWithin_succ (S : Set V) (n : ℕ) :
    ReachWithin r S (n + 1) = S ∪ ReachWithin r (succSet r S) n := by
  ext b
  constructor
  · rintro ⟨a, ha, m, hm, hchain⟩
    cases m with
    | zero =>
        cases hchain
        exact Or.inl ha
    | succ m =>
        cases hchain with
        | cons he hchain =>
            exact Or.inr ⟨_, ⟨a, ha, he⟩, m, by omega, hchain⟩
  · rintro (hb | ⟨x, ⟨a, ha, he⟩, m, hm, hchain⟩)
    · exact ⟨b, hb, 0, Nat.zero_le _, .refl⟩
    · exact ⟨a, ha, m + 1, by omega, .cons he hchain⟩

/-- The pruning lemma behind the work list.  If successors of `C` land
back in `C ∪ S`, then searching from `S \ C` and adding `C` afterwards
finds everything searching from `S` finds: a path that enters `C`
either ends there or leaves through `S` with steps to spare. -/
theorem reachWithin_prune {C S : Set V} (hC : succSet r C ⊆ C ∪ S) (n : ℕ) :
    C ∪ ReachWithin r (S \ C) n = C ∪ ReachWithin r S n := by
  have key : ∀ {m a b}, RelPow r m a b → a ∈ C ∪ S →
      b ∈ C ∪ ReachWithin r (S \ C) m := by
    intro m a b h
    induction h with
    | @refl a =>
        intro ha
        by_cases hC' : a ∈ C
        · exact Or.inl hC'
        · have haS : a ∈ S := by
            cases ha with
            | inl h => exact absurd h hC'
            | inr h => exact h
          exact Or.inr ⟨a, ⟨haS, hC'⟩, 0, le_rfl, .refl⟩
    | @cons m a b c he hchain ih =>
        intro ha
        by_cases haC : a ∈ C
        · have hb : b ∈ C ∪ S := hC ⟨a, haC, he⟩
          cases ih hb with
          | inl h => exact Or.inl h
          | inr h =>
              exact Or.inr (reachWithin_mono_nat _ (Nat.le_succ m) h)
        · have haS : a ∈ S := by
            cases ha with
            | inl h => exact absurd h haC
            | inr h => exact h
          exact Or.inr ⟨a, ⟨haS, haC⟩, m + 1, le_rfl, .cons he hchain⟩
  apply Set.Subset.antisymm
  · exact Set.union_subset Set.subset_union_left
      (fun _ hb => Or.inr (reachWithin_mono_set Set.sdiff_subset n hb))
  · rintro b (hb | ⟨a, ha, m, hm, hchain⟩)
    · exact Or.inl hb
    · cases key hchain (Or.inr ha) with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (reachWithin_mono_nat _ hm h)

/-! ### The generic work list -/

/-- The set operations the work list needs, as a structure with their
specifications. Union takes a list, because a frontier is a list even when
the seen set is a tree. -/
structure SetAccess (α β : Type*) where
  /-- Union a frontier list into a represented set. -/
  un : List α → β → β
  /-- The mathematical set a represented value stands for. -/
  setOf : β → Set α
  /-- Boolean membership in a represented set. -/
  memb : α → β → Bool
  /-- The represented empty set. -/
  empty : β
  /-- Union with a list represents the union of the two mathematical sets. -/
  un_spec : ∀ as bs, setOf (un as bs) = {x | x ∈ as} ∪ setOf bs
  /-- Boolean membership agrees with the abstraction. -/
  memb_spec : ∀ a bs, memb a bs = true ↔ a ∈ setOf bs
  /-- The represented empty set abstracts to the empty set. -/
  empty_spec : setOf empty = ∅

/-- The generic work list. With no steps left it unions the frontier into the
seen set; otherwise an empty frontier returns the seen set, and a nonempty
frontier is moved into the seen set while only its unseen successors are kept
for the next step. -/
def relpowImpl {α β : Type*} (succ : List α → List α) (A : SetAccess α β)
    (new : List α) (seen : β) : ℕ → β
  | 0 => A.un new seen
  | n + 1 =>
      match new with
      | [] => seen
      | _ :: _ =>
          let have' := A.un new seen
          relpowImpl succ A ((succ new).filter fun x => !(A.memb x have'))
            have' n

variable {β : Type*} {A : SetAccess V β} {succ : List V → List V}

/-- **The work list computes bounded reachability**, from any seen set
that's closed up to its frontier.  The initial call, with nothing seen,
is the case the closure uses. -/
theorem relpowImpl_spec
    (hsucc : ∀ as, {x | x ∈ succ as} = succSet r {x | x ∈ as})
    {new : List V} {haveS : β} {n : ℕ}
    (hclosed : succSet r (A.setOf haveS) ⊆ A.setOf haveS ∪ {x | x ∈ new}) :
    A.setOf (relpowImpl succ A new haveS n) =
      A.setOf haveS ∪ ReachWithin r {x | x ∈ new} n := by
  induction n generalizing new haveS with
  | zero =>
      change A.setOf (A.un new haveS) = _
      rw [A.un_spec, reachWithin_zero, Set.union_comm]
  | succ n ih =>
      cases new with
      | nil =>
          change A.setOf haveS = _
          simp [reachWithin_empty]
      | cons a as =>
          set new := a :: as with hnew
          set C : Set V := A.setOf haveS ∪ {x | x ∈ new} with hC
          have hhave' : A.setOf (A.un new haveS) = C := by
            rw [A.un_spec, hC, Set.union_comm]
          have hfrontier :
              {x | x ∈ (succ new).filter fun x => !(A.memb x (A.un new haveS))} =
                succSet r {x | x ∈ new} \ C := by
            ext x
            simp only [Set.mem_ofPred_eq, List.mem_filter, Set.mem_sdiff,
 ]
            have hx : x ∈ succ new ↔ x ∈ succSet r {x | x ∈ new} := by
              rw [← hsucc]
              exact Iff.rfl
            rw [hx]
            constructor
            · rintro ⟨h₁, h₂⟩
              refine ⟨h₁, fun hxC => ?_⟩
              have hmemb : A.memb x (A.un new haveS) = true := by
                rw [A.memb_spec, hhave']
                exact hxC
              rw [hmemb] at h₂
              cases h₂
            · rintro ⟨h₁, h₂⟩
              refine ⟨h₁, ?_⟩
              cases hmemb : A.memb x (A.un new haveS) with
              | false => rfl
              | true =>
                  rw [A.memb_spec, hhave'] at hmemb
                  exact absurd hmemb h₂
          have hsuccC : succSet r C ⊆ C ∪ succSet r {x | x ∈ new} := by
            rintro b ⟨x, hx, he⟩
            cases hx with
            | inl hx =>
                exact Or.inl (hclosed ⟨x, hx, he⟩)
            | inr hx =>
                exact Or.inr ⟨x, hx, he⟩
          have hclosed' : succSet r (A.setOf (A.un new haveS)) ⊆
              A.setOf (A.un new haveS) ∪
                {x | x ∈ (succ new).filter
                  fun x => !(A.memb x (A.un new haveS))} := by
            rw [hhave', hfrontier]
            intro b hb
            cases hsuccC hb with
            | inl h => exact Or.inl h
            | inr h =>
                by_cases hbC : b ∈ C
                · exact Or.inl hbC
                · exact Or.inr ⟨h, hbC⟩
          have hstep : relpowImpl succ A new haveS (n + 1) =
              relpowImpl succ A
                ((succ new).filter fun x => !(A.memb x (A.un new haveS)))
                (A.un new haveS) n := rfl
          rw [hstep, ih hclosed', hhave', hfrontier, reachWithin_succ,
            reachWithin_prune hsuccC n]
          ext x
          simp only [Set.mem_union, hC]
          tauto

/-- Bounded reachability from sources, with nothing seen yet
-/
theorem relpowImpl_empty
    (hsucc : ∀ as, {x | x ∈ succ as} = succSet r {x | x ∈ as})
    (new : List V) (n : ℕ) :
    A.setOf (relpowImpl succ A new A.empty n) =
      ReachWithin r {x | x ∈ new} n := by
  have h := relpowImpl_spec (A := A) hsucc (new := new) (haveS := A.empty)
    (n := n) (by rw [A.empty_spec]; rintro b ⟨x, hx, -⟩; cases hx)
  rwa [A.empty_spec, Set.empty_union] at h

/-! ### From bounded reachability to the closure -/

private theorem relPow_of_vwalkBet {G : DGraph V} {p : List V} {u v : V}
    (h : VWalkBet G u p v) :
    RelPow (fun a b => (a, b) ∈ G) (p.length - 1) u v := by
  refine induct_vwalk_bet (P := fun p a b =>
    RelPow (fun a b => (a, b) ∈ G) (p.length - 1) a b) h ?_ ?_
  · intro z _
    exact .refl
  · intro a b zs c he _ ih
    have hlen : (a :: b :: zs).length - 1 = ((b :: zs).length - 1) + 1 := by
      simp
    rw [hlen]
    exact .cons he ih

/-- **A finite edge list needs at most as many steps as it has edges.**
Cycle removal in the graph library gives a walk with distinct vertices, whose
distinct edges all come from the list. -/
theorem reflTransGen_list_iff {rel : List (V × V)} {a b : V} :
    Relation.ReflTransGen (fun x y => (x, y) ∈ rel) a b ↔
      ∃ m ≤ rel.length, RelPow (fun x y => (x, y) ∈ rel) m a b := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      exact ⟨0, Nat.zero_le _, .refl⟩
    · have ha : a ∈ dVs {e | e ∈ rel} := by
        cases h.cases_head with
        | inl h => exact absurd h hab
        | inr h =>
            obtain ⟨c, he, -⟩ := h
            exact mem_dVs_of_edge_left he
      have hreach : reachable {e | e ∈ rel} a b := ⟨ha, h⟩
      obtain ⟨p, hp⟩ := reachable_exists_distinct_vwalkBet hreach
      refine ⟨p.length - 1, ?_, relPow_of_vwalkBet hp.1⟩
      have hle := List.Nodup.length_le_of_subset (nodup_edgesOfWalk hp.2)
        (fun e he => hp.1.edges_subset e he)
      rwa [edgesOfWalk_length] at hle
  · rintro ⟨m, -, hchain⟩
    exact hchain.toReflTransGen

/-- Reflexive transitive closure by work list, with the edge count as the
step bound. -/
def rtranclImpl (genSucc : List (V × V) → List V → List V)
    (A : SetAccess V β) (rel : List (V × V)) (as : List V) : β :=
  relpowImpl (genSucc rel) A as A.empty rel.length

/-- Strict transitive closure: start the work list from the sources'
successors, so every vertex found has a first edge. The same edge-count
bound is used for the remaining steps. -/
def tranclImpl (genSucc : List (V × V) → List V → List V)
    (A : SetAccess V β) (rel : List (V × V)) (as : List V) : β :=
  relpowImpl (genSucc rel) A (genSucc rel as) A.empty rel.length

variable {genSucc : List (V × V) → List V → List V} {rel : List (V × V)}
  {as : List V}

/-- The generic reflexive closure is `ReflTransGen` from the sources. -/
theorem rtranclImpl_spec
    (hsucc : ∀ as, {x | x ∈ genSucc rel as} =
      succSet (fun x y => (x, y) ∈ rel) {x | x ∈ as}) :
    A.setOf (rtranclImpl genSucc A rel as) =
      {b | ∃ a ∈ as, Relation.ReflTransGen (fun x y => (x, y) ∈ rel) a b} := by
  unfold rtranclImpl
  rw [relpowImpl_empty hsucc]
  ext b
  constructor
  · rintro ⟨a, ha, m, -, hchain⟩
    exact ⟨a, ha, hchain.toReflTransGen⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨m, hm, hchain⟩ := reflTransGen_list_iff.mp h
    exact ⟨a, ha, m, hm, hchain⟩

/-- The generic strict closure is `TransGen` from the sources. -/
theorem tranclImpl_spec
    (hsucc : ∀ as, {x | x ∈ genSucc rel as} =
      succSet (fun x y => (x, y) ∈ rel) {x | x ∈ as}) :
    A.setOf (tranclImpl genSucc A rel as) =
      {b | ∃ a ∈ as, Relation.TransGen (fun x y => (x, y) ∈ rel) a b} := by
  unfold tranclImpl
  rw [relpowImpl_empty hsucc]
  ext b
  have hfrontier : ∀ x, x ∈ genSucc rel as ↔
      ∃ a ∈ as, (a, x) ∈ rel := by
    intro x
    have h := hsucc as
    have : x ∈ ({x | x ∈ genSucc rel as} : Set V) ↔
        x ∈ succSet (fun x y => (x, y) ∈ rel) {x | x ∈ as} := by rw [h]
    exact this
  constructor
  · rintro ⟨x, hx, m, -, hchain⟩
    obtain ⟨a, ha, he⟩ := (hfrontier x).mp hx
    exact ⟨a, ha, Relation.TransGen.head' he hchain.toReflTransGen⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨x, he, hrest⟩ := Relation.TransGen.head'_iff.mp h
    obtain ⟨m, hm, hchain⟩ := reflTransGen_list_iff.mp hrest
    exact ⟨x, (hfrontier x).mpr ⟨a, ha, he⟩, m, hm, hchain⟩

end TransitiveClosure

/-! ## Lists and `Std` trees

The list instance computes successors by filtering the edge list, and its
union filters out what is already present before appending. The `Std`
instance routes successors through the adjacency map built from the edge list
and keeps the seen set in a tree set. Both membership specifications come
from the same generic theorem. -/

section ListClosure

variable {V : Type*} [DecidableEq V]

/-- Successors by scanning the edge list, duplicates removed. -/
def listSucc (rel : List (V × V)) (as : List V) : List V :=
  ((rel.filter fun e => e.1 ∈ as).map Prod.snd).dedup

/-- `listSucc` lists exactly the one-step successors of its input in the edge list. -/
theorem listSucc_spec (rel : List (V × V)) (as : List V) :
    {x | x ∈ listSucc rel as} =
      succSet (fun x y => (x, y) ∈ rel) {x | x ∈ as} := by
  ext b
  simp only [listSucc, Set.mem_ofPred_eq, List.mem_dedup, List.mem_map,
    List.mem_filter, succSet, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, c⟩, ⟨he, ha⟩, rfl⟩
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨(a, b), ⟨he, ha⟩, rfl⟩

/-- Lists as a `SetAccess`, whose union filters out elements already present. -/
def listSetAccess (V : Type*) [DecidableEq V] : SetAccess V (List V) where
  un xs ys := (xs.filter fun x => x ∉ ys) ++ ys
  setOf xs := {x | x ∈ xs}
  memb x xs := decide (x ∈ xs)
  empty := []
  un_spec := by
    intro xs ys
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_filter,
      Set.mem_union, decide_eq_true_eq]
    tauto
  memb_spec := by intro a bs; simp
  empty_spec := by ext x; simp

/-- The reflexive transitive closure from listed sources, returned as a list. -/
def rtranclListImpl (rel : List (V × V)) (as : List V) : List V :=
  rtranclImpl listSucc (listSetAccess V) rel as

/-- The strict transitive closure from listed sources, returned as a list. -/
def tranclListImpl (rel : List (V × V)) (as : List V) : List V :=
  tranclImpl listSucc (listSetAccess V) rel as

/-- Membership in the list reflexive closure is reflexive-transitive
reachability from some listed source. -/
theorem mem_rtranclListImpl {rel : List (V × V)} {as : List V} {b : V} :
    b ∈ rtranclListImpl rel as ↔
      ∃ a ∈ as, Relation.ReflTransGen (fun x y => (x, y) ∈ rel) a b :=
  by
    have h := rtranclImpl_spec (A := listSetAccess V) (as := as) (listSucc_spec rel)
    change b ∈ (listSetAccess V).setOf (rtranclListImpl rel as) ↔ _
    unfold rtranclListImpl
    rw [h]
    exact Iff.rfl

/-- Membership in the list strict closure is transitive reachability, by at
least one edge, from some listed source. -/
theorem mem_tranclListImpl {rel : List (V × V)} {as : List V} {b : V} :
    b ∈ tranclListImpl rel as ↔
      ∃ a ∈ as, Relation.TransGen (fun x y => (x, y) ∈ rel) a b :=
  by
    have h := tranclImpl_spec (A := listSetAccess V) (as := as) (listSucc_spec rel)
    change b ∈ (listSetAccess V).setOf (tranclListImpl rel as) ↔ _
    unfold tranclListImpl
    rw [h]
    exact Iff.rfl

/-- A table of list closures keyed by edge source, as a function: one closure
per edge source, looked up in an association list, with the singleton as the
answer for a vertex that starts no edge. The table is built when the function
is formed; no sharing or cost property is proved. -/
def memoListRtrancl (rel : List (V × V)) : V → List V :=
  let rm := ((rel.map Prod.fst).dedup).map fun a => (a, rtranclListImpl rel [a])
  fun a => (rm.lookup a).getD [a]

/-- A table of strict list closures keyed by edge source, as a function, with
the empty list for a vertex that starts no listed edge. -/
def memoListTrancl (rel : List (V × V)) : V → List V :=
  let rm := ((rel.map Prod.fst).dedup).map fun a => (a, tranclListImpl rel [a])
  fun a => (rm.lookup a).getD []

private theorem lookup_map_dedup {l : List V} {f : V → List V} {a : V} :
    (l.dedup.map fun x => (x, f x)).lookup a =
      if a ∈ l then some (f a) else none := by
  have key : ∀ l : List V, (l.map fun x => (x, f x)).lookup a =
      if a ∈ l then some (f a) else none := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
        by_cases h : a = x
        · subst h
          simp
        · have hbeq : (a == x) = false := by simp [h]
          simp [List.lookup_cons, hbeq, h, ih]
  rw [key]
  by_cases ha : a ∈ l <;> simp [ha]

/-- The keyed list table returns exactly the vertices reachable from its key
by zero or more listed edges. -/
theorem mem_memoListRtrancl {rel : List (V × V)} {a b : V} :
    b ∈ memoListRtrancl rel a ↔
      Relation.ReflTransGen (fun x y => (x, y) ∈ rel) a b := by
  unfold memoListRtrancl
  rw [lookup_map_dedup]
  by_cases ha : a ∈ rel.map Prod.fst
  · rw [ite_eq_left ha]
    simp only [Option.getD_some, mem_rtranclListImpl, List.mem_singleton]
    constructor
    · rintro ⟨x, rfl, h⟩; exact h
    · intro h; exact ⟨a, rfl, h⟩
  · rw [ite_eq_right ha]
    simp only [Option.getD_none, List.mem_singleton]
    constructor
    · rintro rfl; exact .refl
    · intro h
      cases h.cases_head with
      | inl h => exact h.symm
      | inr h =>
          obtain ⟨c, he, -⟩ := h
          exact absurd (List.mem_map_of_mem he) ha

/-- The keyed strict list table returns exactly the vertices reachable from
its key by one or more listed edges. -/
theorem mem_memoListTrancl {rel : List (V × V)} {a b : V} :
    b ∈ memoListTrancl rel a ↔
      Relation.TransGen (fun x y => (x, y) ∈ rel) a b := by
  unfold memoListTrancl
  rw [lookup_map_dedup]
  by_cases ha : a ∈ rel.map Prod.fst
  · rw [ite_eq_left ha]
    simp only [Option.getD_some, mem_tranclListImpl, List.mem_singleton]
    constructor
    · rintro ⟨x, rfl, h⟩; exact h
    · intro h; exact ⟨a, rfl, h⟩
  · rw [ite_eq_right ha]
    simp only [Option.getD_none, List.not_mem_nil, false_iff]
    intro h
    obtain ⟨c, he, -⟩ := Relation.TransGen.head'_iff.mp h
    exact ha (List.mem_map_of_mem he)

end ListClosure

section TreeClosure

variable {V : Type*} [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] [Inhabited V]

/-- The union of a list of `Std` tree sets, folded from the empty set. -/
def treeUnionList (l : List (TreeVertexSet V)) : TreeVertexSet V :=
  l.foldl (fun r s => r ∪ s) ∅

omit [Std.LawfulEqOrd V] [Inhabited V] in
/-- Membership in a union of tree sets: an element is present exactly when
some listed set contains it. -/
theorem tree_mem_unionList {l : List (TreeVertexSet V)} {x : V} :
    x ∈ treeUnionList l ↔ ∃ s ∈ l, x ∈ s := by
  have key : ∀ (l : List (TreeVertexSet V)) (r : TreeVertexSet V),
      x ∈ l.foldl (fun r s => r ∪ s) r ↔ x ∈ r ∨ ∃ s ∈ l, x ∈ s := by
    intro l
    induction l with
    | nil => intro r; simp
    | cons s l ih =>
        intro r
        simp only [List.foldl_cons, ih, List.mem_cons,
          Std.ExtTreeSet.mem_union_iff]
        constructor
        · rintro ((h | h) | ⟨t, ht, hx⟩)
          · exact Or.inl h
          · exact Or.inr ⟨s, Or.inl rfl, h⟩
          · exact Or.inr ⟨t, Or.inr ht, hx⟩
        · rintro (h | ⟨t, rfl | ht, hx⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr hx)
          · exact Or.inr ⟨t, ht, hx⟩
  unfold treeUnionList
  rw [key]
  simp

/-- Successors through the `Std` adjacency map of an edge list: collect the
frontier's stored neighbourhoods, union them, and list the result. The
adjacency map is rebuilt from the edge list on each call, so this definition
by itself supports no claim about the cost of a closure run. -/
def treeSucc (rel : List (V × V)) (as : List V) : List V :=
  (treeUnionList (as.map fun a => treeNeighb (treeGraphOfEdges rel) a)).toList

/-- `treeSucc` lists exactly the one-step successors of its input in the edge
list. -/
theorem treeSucc_spec (rel : List (V × V)) (as : List V) :
    {x | x ∈ treeSucc rel as} =
      succSet (fun x y => (x, y) ∈ rel) {x | x ∈ as} := by
  ext b
  simp only [treeSucc, Set.mem_ofPred_eq, succSet, Std.ExtTreeSet.mem_toList]
  rw [tree_mem_unionList]
  constructor
  · rintro ⟨s, hs, hb⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    refine ⟨a, ha, ?_⟩
    have h : (a, b) ∈ (treePairGraph V).digraphAbs (treeGraphOfEdges rel) :=
      treePairGraph_mem_digraphAbs.mpr hb
    rwa [treeGraphOfEdges_digraphAbs] at h
  · rintro ⟨a, ha, he⟩
    refine ⟨treeNeighb (treeGraphOfEdges rel) a, List.mem_map_of_mem ha, ?_⟩
    apply treePairGraph_mem_digraphAbs.mp
    rw [treeGraphOfEdges_digraphAbs]
    exact he

/-- `Std` tree sets as a `SetAccess`: union with the frontier as a tree set,
and membership by `Std.ExtTreeSet.contains`. -/
def treeSetAccess (V : Type*) [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] :
    SetAccess V (TreeVertexSet V) where
  un xs s := s ∪ treeSetOfList xs
  setOf s := {x | x ∈ s}
  memb x s := s.contains x
  empty := ∅
  un_spec := by
    intro xs s
    ext x
    simp [tree_mem_ofList, or_comm]
  memb_spec := fun _ _ => Std.ExtTreeSet.contains_iff_mem
  empty_spec := by ext x; simp

/-- The reflexive transitive closure from a list of sources, computed by the
work list and returned as a `Std` tree set. -/
def rtranclTreeImpl (rel : List (V × V)) (as : List V) : TreeVertexSet V :=
  rtranclImpl treeSucc (treeSetAccess V) rel as

/-- The strict transitive closure from a list of sources, computed by the
work list and returned as a `Std` tree set. -/
def tranclTreeImpl (rel : List (V × V)) (as : List V) : TreeVertexSet V :=
  tranclImpl treeSucc (treeSetAccess V) rel as

/-- Membership in the `Std` reflexive closure is reflexive-transitive
reachability from some listed source. A source that starts no listed edge is
still present, by reflexivity. -/
theorem mem_rtranclTreeImpl {rel : List (V × V)} {as : List V} {b : V} :
    b ∈ rtranclTreeImpl rel as ↔
      ∃ a ∈ as, Relation.ReflTransGen (fun x y => (x, y) ∈ rel) a b := by
  have h := rtranclImpl_spec (A := treeSetAccess V) (as := as) (treeSucc_spec rel)
  change b ∈ (treeSetAccess V).setOf (rtranclTreeImpl rel as) ↔ _
  unfold rtranclTreeImpl
  rw [h]
  exact Iff.rfl

/-- Membership in the `Std` strict closure is transitive reachability, by at
least one edge, from some listed source. -/
theorem mem_tranclTreeImpl {rel : List (V × V)} {as : List V} {b : V} :
    b ∈ tranclTreeImpl rel as ↔
      ∃ a ∈ as, Relation.TransGen (fun x y => (x, y) ∈ rel) a b := by
  have h := tranclImpl_spec (A := treeSetAccess V) (as := as) (treeSucc_spec rel)
  change b ∈ (treeSetAccess V).setOf (tranclTreeImpl rel as) ↔ _
  unfold tranclTreeImpl
  rw [h]
  exact Iff.rfl

/-- The reflexive closure in the graph vocabulary of this development.
`reachable` also asks the source to be a vertex of the graph, so this form
takes sources that are vertices; `mem_rtranclTreeImpl` needs no such
hypothesis. -/
theorem mem_rtranclTreeImpl_reachable {rel : List (V × V)} {as : List V}
    {b : V} (hsrc : {x | x ∈ as} ⊆ dVs {e | e ∈ rel}) :
    b ∈ rtranclTreeImpl rel as ↔ ∃ a ∈ as, reachable {e | e ∈ rel} a b := by
  rw [mem_rtranclTreeImpl]
  exact exists_congr fun a => and_congr_right fun ha =>
    ⟨fun h => ⟨hsrc ha, h⟩, fun h => h.2⟩

/-- The strict closure in the graph vocabulary: `reachable1` needs no vertex
hypothesis, since a first edge supplies one. -/
theorem mem_tranclTreeImpl_reachable1 {rel : List (V × V)} {as : List V}
    {b : V} :
    b ∈ tranclTreeImpl rel as ↔ ∃ a ∈ as, reachable1 {e | e ∈ rel} a b :=
  mem_tranclTreeImpl

omit [Inhabited V] in
private theorem get?_foldl_treeInsert_fn {δ : Type*} (l : List V) (f : V → δ)
    (m : Std.ExtTreeMap V δ) (u : V) :
    (u ∈ l → (l.foldl (fun m x => m.insert x (f x)) m).get? u =
        some (f u)) ∧
      (u ∉ l → (l.foldl (fun m x => m.insert x (f x)) m).get? u =
        m.get? u) := by
  induction l generalizing m with
  | nil => exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  | cons a l ih =>
      simp only [List.foldl_cons, List.mem_cons]
      constructor
      · rintro (rfl | hl)
        · by_cases h : u ∈ l
          · exact (ih _).1 h
          · rw [(ih _).2 h]; simp
        · exact (ih _).1 hl
      · intro h
        have hu : u ≠ a := fun hh => h (Or.inl hh)
        have hl : u ∉ l := fun hh => h (Or.inr hh)
        rw [(ih _).2 hl]
        have hcmp : compare a u ≠ .eq := by
          simp only [ne_eq, Std.compare_eq_iff_eq]
          exact fun hh => hu hh.symm
        change (m.insert a (f a))[u]? = m[u]?
        rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right hcmp]

/-- A table of reflexive closures keyed by edge source, as a function: the
closure of each source that starts a listed edge is stored in a `Std` tree
map, and a vertex that starts no listed edge gets its singleton. The table is
built when the function is formed; no sharing or cost property is proved. -/
def memoTreeRtrancl (rel : List (V × V)) : V → TreeVertexSet V :=
  let rm := (treeSetOfList (rel.map Prod.fst)).toList.foldl
    (fun m a => m.insert a (rtranclTreeImpl rel [a]))
      (∅ : Std.ExtTreeMap V (TreeVertexSet V))
  fun a => (rm.get? a).getD (treeSetOfList [a])

/-- A table of strict closures keyed by edge source, as a function, with the
empty set for a vertex that starts no listed edge. -/
def memoTreeTrancl (rel : List (V × V)) : V → TreeVertexSet V :=
  let rm := (treeSetOfList (rel.map Prod.fst)).toList.foldl
    (fun m a => m.insert a (tranclTreeImpl rel [a]))
      (∅ : Std.ExtTreeMap V (TreeVertexSet V))
  fun a => (rm.get? a).getD ∅

/-- The keyed reflexive table returns exactly the vertices reachable from its
key by zero or more listed edges. -/
theorem mem_memoTreeRtrancl {rel : List (V × V)} {a b : V} :
    b ∈ memoTreeRtrancl rel a ↔
      Relation.ReflTransGen (fun x y => (x, y) ∈ rel) a b := by
  unfold memoTreeRtrancl
  by_cases ha : a ∈ rel.map Prod.fst
  · have hmem : a ∈ (treeSetOfList (rel.map Prod.fst)).toList := by
      rw [Std.ExtTreeSet.mem_toList]
      exact tree_mem_ofList.mpr ha
    rw [(get?_foldl_treeInsert_fn _ _ _ a).1 hmem]
    simp only [Option.getD_some, mem_rtranclTreeImpl, List.mem_singleton]
    constructor
    · rintro ⟨x, rfl, h⟩; exact h
    · intro h; exact ⟨a, rfl, h⟩
  · have hmem : a ∉ (treeSetOfList (rel.map Prod.fst)).toList := by
      rw [Std.ExtTreeSet.mem_toList]
      exact fun h => ha (tree_mem_ofList.mp h)
    rw [(get?_foldl_treeInsert_fn _ _ _ a).2 hmem]
    have hget : (∅ : Std.ExtTreeMap V (TreeVertexSet V)).get? a = none := by simp
    rw [hget]
    simp only [Option.getD_none, tree_mem_ofList, List.mem_singleton]
    constructor
    · rintro rfl; exact .refl
    · intro h
      cases h.cases_head with
      | inl h => exact h.symm
      | inr h =>
          obtain ⟨c, he, -⟩ := h
          exact absurd (List.mem_map_of_mem he) ha

/-- The keyed strict table returns exactly the vertices reachable from its
key by one or more listed edges. -/
theorem mem_memoTreeTrancl {rel : List (V × V)} {a b : V} :
    b ∈ memoTreeTrancl rel a ↔
      Relation.TransGen (fun x y => (x, y) ∈ rel) a b := by
  unfold memoTreeTrancl
  by_cases ha : a ∈ rel.map Prod.fst
  · have hmem : a ∈ (treeSetOfList (rel.map Prod.fst)).toList := by
      rw [Std.ExtTreeSet.mem_toList]
      exact tree_mem_ofList.mpr ha
    rw [(get?_foldl_treeInsert_fn _ _ _ a).1 hmem]
    simp only [Option.getD_some, mem_tranclTreeImpl, List.mem_singleton]
    constructor
    · rintro ⟨x, rfl, h⟩; exact h
    · intro h; exact ⟨a, rfl, h⟩
  · have hmem : a ∉ (treeSetOfList (rel.map Prod.fst)).toList := by
      rw [Std.ExtTreeSet.mem_toList]
      exact fun h => ha (tree_mem_ofList.mp h)
    rw [(get?_foldl_treeInsert_fn _ _ _ a).2 hmem]
    have hget : (∅ : Std.ExtTreeMap V (TreeVertexSet V)).get? a = none := by simp
    rw [hget]
    simp only [Option.getD_none, Std.ExtTreeSet.not_mem_empty, false_iff]
    intro h
    obtain ⟨c, he, -⟩ := Relation.TransGen.head'_iff.mp h
    exact ha (List.mem_map_of_mem he)

variable [DecidableEq V]

/-- The list and `Std` reflexive closures contain the same vertices. -/
theorem rtrancl_impls_agree {rel : List (V × V)} {as : List V} {b : V} :
    b ∈ rtranclListImpl rel as ↔ b ∈ rtranclTreeImpl rel as := by
  rw [mem_rtranclListImpl, mem_rtranclTreeImpl]

/-! #### The closure is what the searches find -/

variable {l : List (V × V)} {as : List V}
  {hsrc : {x | x ∈ as} ⊆ dVs {e | e ∈ l}}

omit [DecidableEq V] in
/-- **The computed closure is the set of vertices breadth-first search
visits**, for sources that are vertices of the listed graph.  Both sides
are empty for the empty source list.  The agreement goes through
reachability rather than a step-by-step simulation, so it says nothing
about distance levels or the parents DAG.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_1`)][abdulaziz2025graphtraversalafp]; the closure and its identification with the
run are proved in this development. -/
theorem rtranclTreeImpl_eq_bfs_visited :
    {x | x ∈ rtranclTreeImpl l as} =
      (treeBFSContextOfEdges l as hsrc).tSet
        ((treeBFSContextOfEdges l as hsrc).bfs
          (treeBFSContextOfEdges l as hsrc).initialState).visited := by
  ext b
  simp only [Set.mem_ofPred_eq]
  rw [(treeBFSContextOfEdges l as hsrc).mem_bfs_visited_iff,
    mem_rtranclTreeImpl_reachable hsrc]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ?_, ?_⟩
    · change a ∈ treeSetOfList as
      exact tree_mem_ofList.mpr ha
    · change reachable ((treePairGraph V).digraphAbs (treeGraphOfEdges l)) a b
      rwa [treeGraphOfEdges_digraphAbs]
  · rintro ⟨a, ha, h⟩
    have ha' : a ∈ as := tree_mem_ofList.mp ha
    refine ⟨a, ha', ?_⟩
    have h' : reachable ((treePairGraph V).digraphAbs (treeGraphOfEdges l)) a b := h
    rwa [treeGraphOfEdges_digraphAbs] at h'

variable {s t : V} {hs : s ∈ dVs {e | e ∈ l}}

/-- **The closure decides the depth-first target test.** A target is in the
closure of the source exactly when the `Std` depth-first search on the same
edge list reports success.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, `DFS_correct_1`
and `DFS_correct_2`)][abdulaziz2025graphtraversalafp]; the closure and its identification with
the run are proved in this development. -/
theorem mem_rtranclTreeImpl_iff_dfs :
    t ∈ rtranclTreeImpl l [s] ↔
      ((treeDFSContextOfEdges l s t hs).dfs
        (treeDFSContextOfEdges l s t hs).initialState).ret = .reachable := by
  rw [mem_rtranclTreeImpl]
  simp only [List.mem_singleton]
  rw [(treeDFSContextOfEdges l s t hs).dfs_ret_reachable_iff]
  constructor
  · rintro ⟨a, rfl, h⟩
    change reachable ((treePairGraph V).digraphAbs (treeGraphOfEdges l)) a t
    rw [treeGraphOfEdges_digraphAbs]
    exact ⟨hs, h⟩
  · intro h
    have h' : reachable ((treePairGraph V).digraphAbs (treeGraphOfEdges l)) s t := h
    rw [treeGraphOfEdges_digraphAbs] at h'
    exact ⟨s, rfl, h'.2⟩

end TreeClosure

end Cslib.Algorithms.Lean.RepresentedGraph
