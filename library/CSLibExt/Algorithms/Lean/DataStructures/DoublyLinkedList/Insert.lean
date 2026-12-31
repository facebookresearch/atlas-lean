/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DoublyLinkedList.Basic
import Mathlib.Data.List.InsertIdx
import Init.Data.List.Perm

/-!
# Doubly-linked list insertion with pointer-event costs

CLRS fourth edition, section 10.2, printed page 261, LIST-INSERT.
An already allocated node is inserted after an allocated node in the source's
five-line order. Each update reads the carried store, including aliased targets.
Freshness is a representation-proof premise, not an execution guard.

The same computation counts executed pointer assignments and the successor NIL
test: four events at the tail, five otherwise. Indexing, record reads, erased
proofs and return are free. This is not physical RAM, persistent-copy, word/bit,
allocation, native execution-time or space complexity.

The return and pointwise equations preserve access-valid aliases. Canonical
`Represents` insertion uses `List.insertIdx`; another disjoint represented
list is preserved by the same store's frame theorem.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DoublyLinkedList

open Cslib.Algorithms.Lean

universe u

private lemma get_set {α : Type u} {n : Nat} (s : Vector α n)
    (i j : Fin n) (value : α) :
    (s.set i.val value i.isLt).get j = if i = j then value else s.get j := by
  change (s.set i.val value i.isLt)[j.val] = if i = j then value else s[j.val]
  rw [Vector.getElem_set]
  simp only [Fin.ext_iff]

/-- Writing `some value` into an allocated cell `i` of a store keeps the allocation status of
every cell. -/
public lemma allocated_set {α : Type u} {n : Nat} (s : Vector (Option α) n)
    (i : Fin n) (h : (s.get i).isSome) (value : α) (j : Fin n) :
    ((s.set i.val (some value) i.isLt).get j).isSome = (s.get j).isSome := by
  rw [get_set]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Option.isSome_some]
    exact h.symm
  · simp only [hij, ite_false]

/-- If the cells `x` and `y` of a store are allocated, then writing into `x` its node with the
next pointer of `y` leaves the next pointer of the node at `y` unchanged, also when `x = y`. -/
public lemma next_get_set_next_of_isSome {α : Type u} {n : Nat}
    (s : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (s.get x).isSome) (hy : (s.get y).isSome) :
    let value := { (s.get x).get hx with next := ((s.get y).get hy).next }
    let updated := s.set x.val (some value) x.isLt
    ((updated.get y).get ((allocated_set s x hx value y).trans hy)).next =
      ((s.get y).get hy).next := by
  dsimp only
  by_cases hxy : x = y
  · subst y
    simp only [get_set, ite_true, Option.get_some]
  · simp only [get_set, hxy, ite_false]

/-- If the cells `x` and `y` of a store are allocated, then writing into `x` its node with the
previous pointer `some y` leaves the next pointer of the node at `y` unchanged, also when
`x = y`. -/
public lemma next_get_set_prev_of_isSome {α : Type u} {n : Nat}
    (s : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (s.get x).isSome) (hy : (s.get y).isSome) :
    let value := { (s.get x).get hx with prev := some y }
    let updated := s.set x.val (some value) x.isLt
    ((updated.get y).get ((allocated_set s x hx value y).trans hy)).next =
      ((s.get y).get hy).next := by
  dsimp only
  by_cases hxy : x = y
  · subst y
    simp only [get_set, ite_true, Option.get_some]
  · simp only [get_set, hxy, ite_false]

/-- **Doubly-linked-list insertion (LIST-INSERT).** A store is an array of $n$ cells, each
either empty or holding a node with a payload and optional next and previous pointers to cells.
Given allocated cells $x$ and $y$ such that the successor of $y$, if any, is allocated,
inserting $x$ after $y$ performs the five lines of LIST-INSERT in order, each reading the store
as updated so far: set the next pointer of $x$ to the next pointer of $y$; set the previous
pointer of $x$ to $y$; test whether the next pointer of $y$ is NIL; if it is some cell $z$, set
the previous pointer of $z$ to $x$; set the next pointer of $y$ to $x$. The result is the
updated store, with cost one unit per pointer assignment and per NIL test. -/
public def listInsert {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    TimeM Nat (Vector (Option (Node α (Fin n))) n) := do
  let oldY := (store.get y).get hy
  TimeM.tick 1
  let nextX := { (store.get x).get hx with next := oldY.next }
  let store1 := store.set x.val (some nextX) x.isLt
  have hx1 := (allocated_set store x hx nextX x).trans hx
  have hy1 := (allocated_set store x hx nextX y).trans hy
  TimeM.tick 1
  let prevX := { (store1.get x).get hx1 with prev := some y }
  let store2 := store1.set x.val (some prevX) x.isLt
  have hy2 := (allocated_set store1 x hx1 prevX y).trans hy1
  let currentY2 := (store2.get y).get hy2
  have nextPreserved : currentY2.next = oldY.next :=
    (next_get_set_prev_of_isSome store1 x y hx1 hy1).trans
      (next_get_set_next_of_isSome store x y hx hy)
  TimeM.tick 1
  match he : currentY2.next with
  | none =>
    TimeM.tick 1
    pure (store2.set y.val (some { currentY2 with next := some x }) y.isLt)
  | some z =>
    have hz := hs z (nextPreserved.symm.trans he)
    have hz1 := (allocated_set store x hx nextX z).trans hz
    have hz2 := (allocated_set store1 x hx1 prevX z).trans hz1
    let currentZ := (store2.get z).get hz2
    TimeM.tick 1
    let newZ := { currentZ with prev := some x }
    let store3 := store2.set z.val (some newZ) z.isLt
    have hy3 := (allocated_set store2 z hz2 newZ y).trans hy2
    let currentY3 := (store3.get y).get hy3
    TimeM.tick 1
    pure (store3.set y.val (some { currentY3 with next := some x }) y.isLt)

/-- Writing `some (f v)` into an allocated cell `i` holding `v` is writing `(s.get i).map f`. -/
public lemma set_map_get {α : Type u} {n : Nat} (s : Vector (Option α) n)
    (i : Fin n) (h : (s.get i).isSome) (f : α → α) :
    s.set i.val (some (f ((s.get i).get h))) i.isLt =
      s.set i.val ((s.get i).map f) i.isLt := by
  exact congrArg (fun value => s.set i.val value i.isLt)
    (congrArg (Option.map f) (Option.some_get h))

/-- The first two writes of `listInsert`, which set the next pointer of `x` to that of `y` and
then the previous pointer of `x` to `y`, give the same store as one write of the node at `x`
with both pointers changed. -/
public lemma set_set_next_prev {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome) :
    let nextX := { (store.get x).get hx with next := ((store.get y).get hy).next }
    let store1 := store.set x.val (some nextX) x.isLt
    let hx1 := (allocated_set store x hx nextX x).trans hx
    store1.set x.val (some { (store1.get x).get hx1 with prev := some y }) x.isLt =
      store.set x.val
        (some { (store.get x).get hx with
          next := ((store.get y).get hy).next, prev := some y }) x.isLt := by
  dsimp only
  simp only [get_set, ite_true, Option.get_some, Vector.set_set]

/-- **Insertion as a case split on the original successor.** For a store $S$ and allocated cells
$x$ and $y$ such that the successor of $y$ in $S$, if any, is allocated, let $S_1$ be $S$ with
cell $x$ replaced by the node of $x$ with next pointer the next pointer of $y$ in $S$ and previous
pointer $y$. If $y$ has no successor in $S$, inserting $x$ after $y$ returns $S_1$ with the next
pointer of cell $y$ replaced by $x$, at cost $4$. If the successor of $y$ in $S$ is a cell $z$, let
$S_2$ be $S_1$ with the previous pointer of cell $z$ replaced by $x$; the insertion returns $S_2$
with the next pointer of cell $y$ replaced by $x$, at cost $5$. -/
private lemma listInsert_eq_match {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    let updated := store.set x.val (some { (store.get x).get hx with
      next := ((store.get y).get hy).next, prev := some y }) x.isLt
    listInsert store x y hx hy hs = match ((store.get y).get hy).next with
      | none => ⟨updated.set y.val ((updated.get y).map fun (node : Node α (Fin n)) =>
          { node with next := some x }) y.isLt, 4⟩
      | some z =>
        let backlinked := updated.set z.val ((updated.get z).map fun (node : Node α (Fin n)) =>
          { node with prev := some x }) z.isLt
        ⟨backlinked.set y.val ((backlinked.get y).map fun (node : Node α (Fin n)) =>
          { node with next := some x }) y.isLt, 5⟩ := by
  intro updated
  let oldY := (store.get y).get hy
  let nextX := { (store.get x).get hx with next := oldY.next }
  let store1 := store.set x.val (some nextX) x.isLt
  have hx1 := (allocated_set store x hx nextX x).trans hx
  have hy1 := (allocated_set store x hx nextX y).trans hy
  let prevX := { (store1.get x).get hx1 with prev := some y }
  let store2 := store1.set x.val (some prevX) x.isLt
  have hy2 := (allocated_set store1 x hx1 prevX y).trans hy1
  let currentY2 := (store2.get y).get hy2
  have hp : currentY2.next = oldY.next :=
    (next_get_set_prev_of_isSome store1 x y hx1 hy1).trans
      (next_get_set_next_of_isSome store x y hx hy)
  have hS2 : store2 = updated := set_set_next_prev store x y hx hy
  simp only [listInsert]
  split
  · rename_i he
    have hOld : ((store.get y).get hy).next = none := hp.symm.trans he
    refine TimeM.ext ?_ (by simp [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hOld])
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    calc
      _ = store2.set y.val ((store2.get y).map fun (node : Node α (Fin n)) =>
          { node with next := some x }) y.isLt :=
        set_map_get store2 y hy2 (fun node => { node with next := some x })
      _ = _ := by rw [hS2, hOld]
  · rename_i z he
    have hOld : ((store.get y).get hy).next = some z := hp.symm.trans he
    have hz := hs z hOld
    have hz1 := (allocated_set store x hx nextX z).trans hz
    have hz2 := (allocated_set store1 x hx1 prevX z).trans hz1
    let currentZ := (store2.get z).get hz2
    let newZ := { currentZ with prev := some x }
    let store3 := store2.set z.val (some newZ) z.isLt
    have hy3 := (allocated_set store2 z hz2 newZ y).trans hy2
    let backlinked := updated.set z.val
      ((updated.get z).map fun (node : Node α (Fin n)) => { node with prev := some x }) z.isLt
    have hS3 : store3 = backlinked := by
      calc
        _ = store2.set z.val ((store2.get z).map fun (node : Node α (Fin n)) =>
            { node with prev := some x }) z.isLt :=
          set_map_get store2 z hz2 (fun node => { node with prev := some x })
        _ = _ := by rw [hS2]
    refine TimeM.ext ?_ (by simp [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hOld])
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    calc
      _ = store3.set y.val ((store3.get y).map fun (node : Node α (Fin n)) =>
          { node with next := some x }) y.isLt :=
        set_map_get store3 y hy3 (fun node => { node with next := some x })
      _ = _ := by rw [hS3, hOld]

/-- **Cost of doubly-linked-list insertion.** For a store $S$ and allocated cells $x$ and $y$
such that the successor of $y$ in $S$, if any, is allocated, the cost of inserting $x$ after
$y$, counting one unit per pointer assignment and per NIL test, is $5$ if $y$ has a successor
in $S$ and $4$ if the next pointer of $y$ in $S$ is NIL.

No distinctness of $x$ and $y$ is assumed. -/
public theorem listInsert_time {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    (listInsert store x y hx hy hs).time =
      if ((store.get y).get hy).next.isSome then 5 else 4 := by
  rw [listInsert_eq_match]
  cases ((store.get y).get hy).next <;> rfl

/-- **Result of doubly-linked-list insertion.** For a store $S$ and allocated cells $x$ and $y$
such that the successor of $y$ in $S$, if any, is allocated, let $s$ be the next pointer of $y$
in $S$. Let $S_1$ be $S$ with cell $x$ replaced by the node of $x$ with next pointer $s$ and
previous pointer $y$. Let $S_2 = S_1$ if $s$ is NIL; if $s$ is a cell $z$, let $S_2$ be $S_1$
with the previous pointer of the node in cell $z$ of $S_1$ replaced by $x$. Then the store
returned by inserting $x$ after $y$ is $S_2$ with the next pointer of the node in cell $y$ of
$S_2$ replaced by $x$.

No distinctness or representation hypothesis is assumed. -/
public theorem listInsert_ret {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    let updated := store.set x.val (some { (store.get x).get hx with
      next := ((store.get y).get hy).next, prev := some y }) x.isLt
    let backlinked := match ((store.get y).get hy).next with
      | none => updated
      | some z => updated.set z.val
          ((updated.get z).map fun (node : Node α (Fin n)) =>
            { node with prev := some x }) z.isLt
    (listInsert store x y hx hy hs).ret = backlinked.set y.val
      ((backlinked.get y).map fun (node : Node α (Fin n)) =>
        { node with next := some x }) y.isLt := by
  dsimp only
  rw [listInsert_eq_match]
  cases ((store.get y).get hy).next <;> rfl

/-- **Cells after doubly-linked-list insertion.** For a store $S$, allocated cells $x$ and $y$
such that the successor of $y$ in $S$, if any, is allocated, and any cell $z$, let $s$ be the
next pointer of $y$ in $S$. Let $c_1$ be the node of $x$ in $S$ with next pointer replaced by
$s$ and previous pointer replaced by $y$ if $z = x$, and the content of cell $z$ in $S$
otherwise. Let $c_2$ be $c_1$ with previous pointer replaced by $x$ if $s = z$, and $c_1$
otherwise. Then cell $z$ of the store returned by inserting $x$ after $y$ is $c_2$ with next
pointer replaced by $x$ if $z = y$, and $c_2$ otherwise (an empty cell stays empty).

No distinctness of $x$, $y$ and $s$ is assumed. -/
public theorem listInsert_get {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome) :
    let first := if x = z then some { (store.get x).get hx with
      next := ((store.get y).get hy).next, prev := some y } else store.get z
    let second := if ((store.get y).get hy).next = some z then
      first.map (fun (node : Node α (Fin n)) => { node with prev := some x }) else first
    (listInsert store x y hx hy hs).ret.get z =
      if y = z then second.map (fun (node : Node α (Fin n)) =>
        { node with next := some x }) else second := by
  rw [listInsert_ret]
  cases he : ((store.get y).get hy).next with
  | none =>
    by_cases hyz : y = z <;> simp_all [get_set]
  | some w =>
    by_cases hyz : y = z <;> by_cases hwz : w = z <;>
      subst_vars <;> simp_all [get_set]

/-- **Frame property of doubly-linked-list insertion.** For a store $S$ and allocated cells $x$
and $y$ such that the successor of $y$ in $S$, if any, is allocated, let $z$ be a cell with
$z \ne x$, $z \ne y$, and $z$ not the successor of $y$ in $S$. Then cell $z$ of the store
returned by inserting $x$ after $y$ equals cell $z$ of $S$. -/
public theorem listInsert_frame {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome)
    (hxz : x ≠ z) (hyz : y ≠ z) (hsz : ((store.get y).get hy).next ≠ some z) :
    (listInsert store x y hx hy hs).ret.get z = store.get z := by
  rw [listInsert_get]
  simp [hxz, hyz, hsz]

/-- **Doubly-linked-list insertion neither allocates nor frees cells.** For a store $S$ and
allocated cells $x$ and $y$ such that the successor of $y$ in $S$, if any, is allocated, every
cell $z$ of the store returned by inserting $x$ after $y$ is allocated if and only if cell $z$ of
$S$ is allocated. No distinctness of $x$, $y$ and the successor of $y$ is assumed. -/
public theorem listInsert_allocated {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome) :
    ((listInsert store x y hx hy hs).ret.get z).isSome =
      (store.get z).isSome := by
  rw [listInsert_get]
  by_cases hxz : x = z
  · subst z
    split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- **Doubly-linked-list insertion preserves payloads.** For a store $S$ and allocated cells $x$
and $y$ such that the successor of $y$ in $S$, if any, is allocated, every cell $z$ of the store
returned by inserting $x$ after $y$ is empty exactly when cell $z$ of $S$ is empty, and
otherwise holds a node with the same payload as the node in cell $z$ of $S$.

No hypothesis on the payloads, such as distinct keys, is needed. -/
public theorem listInsert_payload {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome) :
    ((listInsert store x y hx hy hs).ret.get z).map Node.payload =
      (store.get z).map Node.payload := by
  rw [listInsert_get]
  by_cases hxz : x = z
  · subst z
    have hp : (store.get x).map Node.payload = some ((store.get x).get hx).payload :=
      (congrArg (Option.map Node.payload) (Option.some_get hx)).symm
    simp only [ite_true]
    split_ifs <;> simp only [Option.map_some] <;> exact hp.symm
  · split_ifs <;> simp_all <;> rfl

/-- **Insertion into a represented doubly-linked list.** Suppose the store $S$ with head $h$
represents the list of distinct cells $(i_0, \dots, i_{m-1})$. Let $k < m$, let $x$ be an
allocated cell not among $i_0, \dots, i_{m-1}$, and assume that cell $i_k$ and its successor in
$S$, if any, are allocated. Then the store returned by inserting $x$ after $i_k$, with the same
head $h$, represents the list $(i_0, \dots, i_k, x, i_{k+1}, \dots, i_{m-1})$.

The hypothesis that $x$ is not in the list is used only in the proof; the insertion itself runs
without it. -/
public theorem listInsert_represents {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x : Fin n)
    (head : Option (Fin n)) (ids : List (Fin n)) (rep : Represents store head ids)
    (fresh : x ∉ ids) (k : Nat) (hk : k < ids.length)
    (hx : (store.get x).isSome) (hy : (store.get ids[k]).isSome)
    (hs : ∀ z, ((store.get ids[k]).get hy).next = some z → (store.get z).isSome) :
    Represents (listInsert store x ids[k] hx hy hs).ret head
      (ids.insertIdx (k + 1) x) := by
  obtain ⟨nd, hh, cells⟩ := rep
  obtain ⟨sel, hsel, -, hnext⟩ := cells k hk
  refine ⟨(List.perm_insertIdx x ids hk).symm.nodup (nd.cons fresh),
    hh.trans (by cases ids <;> rfl), fun i hi => ?_⟩
  rw [List.length_insertIdx_of_le_length hk] at hi
  -- Match the store writes to the old prefix, the fresh cell and the shifted suffix.
  simp only [listInsert_get, hsel, Option.get_some, hnext, List.getElem_insertIdx,
    List.getElem?_insertIdx]
  split
  · specialize cells i (by omega)
    grind
  split
  · grind
  · specialize cells (i - 1) (by omega)
    grind

/-- **Doubly-linked-list insertion preserves disjoint lists.** Suppose the store $S$ with head
$h$ represents the list of cells $(i_0, \dots, i_{m-1})$ and with head $h'$ represents a list
$L'$ of cells, and that the two lists have no cell in common. Let $k < m$, let $x$ be an
allocated cell not in $L'$, and assume that cell $i_k$ and its successor in $S$, if any, are
allocated. Then the store returned by inserting $x$ after $i_k$, with head $h'$, still
represents $L'$. -/
public theorem listInsert_disjoint_represents {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x : Fin n)
    (head otherHead : Option (Fin n)) (ids otherIds : List (Fin n))
    (rep : Represents store head ids) (otherRep : Represents store otherHead otherIds)
    (disjoint : List.Disjoint ids otherIds) (freshOther : x ∉ otherIds)
    (k : Nat) (hk : k < ids.length) (hx : (store.get x).isSome)
    (hy : (store.get ids[k]).isSome)
    (hs : ∀ z, ((store.get ids[k]).get hy).next = some z → (store.get z).isSome) :
    Represents (listInsert store x ids[k] hx hy hs).ret otherHead otherIds := by
  refine ⟨otherRep.1, otherRep.2.1, ?_⟩
  intro i hi
  obtain ⟨node, hn, hp, ht⟩ := otherRep.2.2 i hi
  have hm : otherIds[i] ∈ otherIds := List.getElem_mem hi
  have hxne : x ≠ otherIds[i] := fun he => freshOther (he ▸ hm)
  have hyne : ids[k] ≠ otherIds[i] := fun he => disjoint (List.getElem_mem hk) (he ▸ hm)
  have hsne : ((store.get ids[k]).get hy).next ≠ some otherIds[i] := by
    obtain ⟨sel, hsel, -, hnext⟩ := rep.2.2 k hk
    simp only [hsel, Option.get_some, hnext]
    exact fun he => disjoint (List.mem_of_getElem? he) hm
  refine ⟨node, ?_, hp, ht⟩
  rw [listInsert_frame store x ids[k] otherIds[i] hx hy hs hxne hyne hsne]
  exact hn

end Cslib.Algorithms.Lean.DoublyLinkedList
