/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DoublyLinkedList.Sentinel.Basic
import CSLibExt.Algorithms.Lean.DataStructures.DoublyLinkedList.Insert
import Mathlib.Data.List.Basic

/-!
# Sentinel insertion, CLRS4 section10.2 printed263

Exactly four carried-store assignments, one tick per actual write.
Access-valid aliases are allowed; freshness is a correctness premise only.
The carried-store lemmas are those of `DoublyLinkedList.Insert`.
Its existing public field theorems will be reused only after actual-return equality.
No NIL test, allocation, head update, RAM/bit/space or native-time claim.
-/

set_option autoImplicit false
namespace Cslib.Algorithms.Lean.DoublyLinkedList
open Cslib.Algorithms.Lean
universe u

/-- **Sentinel list insertion (LIST-INSERT′).** Let $S$ be a store of $n$ cells, each empty or
holding a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is not
NIL, and the cell $w$ it points to is allocated. Sentinel insertion of $x$ after $y$ performs four
pointer assignments in order, each costing one time unit, and returns the resulting store: set
the next pointer of $x$ to the next pointer of $y$; set the previous pointer of $x$ to $y$; set
the previous pointer of the successor $w$ of $y$ to $x$; set the next pointer of $y$ to $x$.

Each assignment reads the store left by the previous ones, so aliased cells see earlier writes.
Unlike LIST-INSERT, there is no NIL test. -/
public def sentinelInsert {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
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
  have hn2 : currentY2.next.isSome := by rw [nextPreserved]; exact hn
  let z := currentY2.next.get hn2
  have he : oldY.next = some z :=
    nextPreserved.symm.trans (Option.some_get hn2).symm
  have hz := hs z he
  have hz1 := (allocated_set store x hx nextX z).trans hz
  have hz2 := (allocated_set store1 x hx1 prevX z).trans hz1
  TimeM.tick 1
  let newZ := { (store2.get z).get hz2 with prev := some x }
  let store3 := store2.set z.val (some newZ) z.isLt
  have hy3 := (allocated_set store2 z hz2 newZ y).trans hy2
  TimeM.tick 1
  pure (store3.set y.val
    (some { (store3.get y).get hy3 with next := some x }) y.isLt)

@[expose] public section

/-- **Sentinel insertion takes four steps.** Let $S$ be a store of $n$ cells, each empty or holding
a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is not NIL, and the
cell it points to is allocated. Then sentinel insertion of $x$ after $y$ in $S$ costs exactly $4$
time units, one per pointer assignment.

This counts logical pointer assignments, not full RAM cost. -/
public theorem sentinelInsert_time {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    (sentinelInsert store x y hx hy hn hs).time = 4 := by
  simp [sentinelInsert, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]

/-- **The store after sentinel insertion.** Let $S$ be a store of $n$ cells, each empty or holding
a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is not NIL, and the
cell $w$ it points to is allocated; write $S[c]$ for the node at an allocated cell $c$. Then the
store returned by sentinel insertion of $x$ after $y$ is obtained from $S$ by three updates, each
applied to the result of the previous one: replace the content of $x$ by the node $S[x]$ with next
pointer equal to the next pointer of $S[y]$ and previous pointer $y$; set the previous pointer of
the node at $w$ to $x$; set the next pointer of the node at $y$ to $x$.

No freshness or distinctness of $x$, $y$ and $w$ is assumed. -/
public theorem sentinelInsert_ret {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    let updated := store.set x.val (some { (store.get x).get hx with
      next := ((store.get y).get hy).next, prev := some y }) x.isLt
    let z := ((store.get y).get hy).next.get hn
    let backlinked := updated.set z.val
      ((updated.get z).map fun (node : Node α (Fin n)) =>
        { node with prev := some x }) z.isLt
    (sentinelInsert store x y hx hy hn hs).ret = backlinked.set y.val
      ((backlinked.get y).map fun (node : Node α (Fin n)) =>
        { node with next := some x }) y.isLt := by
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
  have hn2 : currentY2.next.isSome := by rw [hp]; exact hn
  let z := oldY.next.get hn
  have hOld : oldY.next = some z := (Option.some_get hn).symm
  have hzEq : currentY2.next.get hn2 = z := by
    apply Option.some.inj
    exact (Option.some_get hn2).trans (hp.trans hOld)
  have hz := hs z hOld
  have hz1 := (allocated_set store x hx nextX z).trans hz
  have hz2 := (allocated_set store1 x hx1 prevX z).trans hz1
  let newZ := { (store2.get z).get hz2 with prev := some x }
  let store3 := store2.set z.val (some newZ) z.isLt
  have hy3 := (allocated_set store2 z hz2 newZ y).trans hy2
  let updated := store.set x.val (some { (store.get x).get hx with
    next := oldY.next, prev := some y }) x.isLt
  have hS2 : store2 = updated := set_set_next_prev store x y hx hy
  let backlinked := updated.set z.val
    ((updated.get z).map fun (node : Node α (Fin n)) => { node with prev := some x })
    z.isLt
  have hS3 : store3 = backlinked := by
    calc
      _ = store2.set z.val ((store2.get z).map fun (node : Node α (Fin n)) =>
          { node with prev := some x }) z.isLt :=
        set_map_get store2 z hz2 (fun node => { node with prev := some x })
      _ = _ := by rw [hS2]
  change (sentinelInsert store x y hx hy hn hs).ret = backlinked.set y.val
    ((backlinked.get y).map fun (node : Node α (Fin n)) => { node with next := some x })
    y.isLt
  simp only [sentinelInsert, TimeM.ret_bind, TimeM.ret_pure]
  change
    (store2.set (currentY2.next.get hn2).val
      (some { (store2.get (currentY2.next.get hn2)).get _ with prev := some x })
      (currentY2.next.get hn2).isLt).set y.val
      (some { ((store2.set (currentY2.next.get hn2).val
        (some { (store2.get (currentY2.next.get hn2)).get _ with prev := some x })
        (currentY2.next.get hn2).isLt).get y).get _ with next := some x }) y.isLt = _
  simp only [hzEq]
  change store3.set y.val (some { (store3.get y).get hy3 with next := some x }) y.isLt = _
  calc
    _ = store3.set y.val ((store3.get y).map fun (node : Node α (Fin n)) =>
        { node with next := some x }) y.isLt :=
      set_map_get store3 y hy3 (fun node => { node with next := some x })
    _ = _ := by rw [hS3]

private lemma ret_eq_listInsert {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome) :
    (sentinelInsert store x y hx hy hn hs).ret = (listInsert store x y hx hy hs).ret := by
  rw [sentinelInsert_ret, listInsert_ret]
  let z := ((store.get y).get hy).next.get hn
  have he : ((store.get y).get hy).next = some z := (Option.some_get hn).symm
  simp only [he, Option.get_some]

/-- **Sentinel insertion, cell by cell.** Let $S$ be a store of $n$ cells, each empty or holding a
node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is not NIL, and the
cell it points to is allocated; write $S[c]$ for the node at an allocated cell $c$. Let $S'$ be
the store returned by sentinel insertion of $x$ after $y$. Then for every cell $z$, the content of
$z$ in $S'$ is obtained from its content in $S$ by three steps in order: if $z = x$, replace the
content by the node $S[x]$ with next pointer equal to the next pointer of $S[y]$ and previous
pointer $y$; if the next pointer of $S[y]$ is $z$, set the previous pointer to $x$; if $z = y$,
set the next pointer to $x$. The last two steps leave an empty cell empty.

No distinctness of $x$, $y$, $z$ and the successor of $y$ is assumed. -/
public theorem sentinelInsert_get {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome) :
    let first := if x = z then some { (store.get x).get hx with
      next := ((store.get y).get hy).next, prev := some y } else store.get z
    let second := if ((store.get y).get hy).next = some z then
      first.map (fun (node : Node α (Fin n)) => { node with prev := some x }) else first
    (sentinelInsert store x y hx hy hn hs).ret.get z =
      if y = z then second.map (fun (node : Node α (Fin n)) =>
        { node with next := some x }) else second := by
  simp only [ret_eq_listInsert]
  exact listInsert_get store x y z hx hy hs

/-- **Sentinel insertion leaves other cells unchanged.** Let $S$ be a store of $n$ cells, each
empty or holding a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is
not NIL, and the cell it points to is allocated. Let $S'$ be the store returned by sentinel
insertion of $x$ after $y$. If a cell $z$ differs from $x$ and from $y$, and the next pointer of
$y$ in $S$ is not $z$, then $z$ has the same content in $S'$ as in $S$. -/
public theorem sentinelInsert_frame {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome)
    (hxz : x ≠ z) (hyz : y ≠ z) (hsz : ((store.get y).get hy).next ≠ some z) :
    (sentinelInsert store x y hx hy hn hs).ret.get z = store.get z := by
  simp only [ret_eq_listInsert]
  exact listInsert_frame store x y z hx hy hs hxz hyz hsz

/-- **Sentinel insertion preserves allocation.** Let $S$ be a store of $n$ cells, each empty or
holding a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is not NIL,
and the cell it points to is allocated. Let $S'$ be the store returned by sentinel insertion of
$x$ after $y$. Then every cell $z$ is allocated in $S'$ if and only if it is allocated in $S$.

No distinctness of $x$, $y$, $z$ and the successor of $y$ is assumed. -/
public theorem sentinelInsert_allocated {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome) :
    ((sentinelInsert store x y hx hy hn hs).ret.get z).isSome =
      (store.get z).isSome := by
  simp only [ret_eq_listInsert]
  exact listInsert_allocated store x y z hx hy hs

/-- **Sentinel insertion preserves payloads.** Let $S$ be a store of $n$ cells, each empty or
holding a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is not NIL,
and the cell it points to is allocated. Let $S'$ be the store returned by sentinel insertion of
$x$ after $y$. Then for every cell $z$, either $z$ is empty in both $S$ and $S'$, or it holds a
node in both and the two nodes have the same payload, including keys and satellite data. -/
public theorem sentinelInsert_payload {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y z : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ w, ((store.get y).get hy).next = some w → (store.get w).isSome) :
    ((sentinelInsert store x y hx hy hn hs).ret.get z).map Node.payload =
      (store.get z).map Node.payload := by
  simp only [ret_eq_listInsert]
  exact listInsert_payload store x y z hx hy hs

private lemma circular_next_boundary {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (s : Fin n)
    (before after : List (Fin n))
    (hc : CircularRepresents store s (before ++ after)) :
    ∃ node, store.get (before.getLastD s) = some node ∧
      node.next = some (after.headD s) := by
  rcases List.eq_nil_or_concat' before with h | ⟨l, a, h⟩
  · subst before
    obtain ⟨node, hn, hnext, _⟩ := hc.2.2.1
    exact ⟨node, hn, hnext⟩
  · rw [h, List.getLastD_concat]
    obtain ⟨node, hn, _, hnext⟩ := hc.2.2.2 l a after
      (by rw [h]; simp only [List.append_assoc, List.singleton_append])
    exact ⟨node, hn, hnext⟩

/-- Suppose `a` does not occur in `m`. Take the first element of `m ++ r`, or `s` if that list is
empty, and replace it by `x` when the last element of `a :: m` equals `a`. The result is the
first element of `m ++ x :: r`. Below, `a` is the sentinel or a data cell. -/
private lemma next_boundary {α : Type u} [DecidableEq α] {a : α} {m : List α}
    (h : a ∉ m) (r : List α) (s x : α) :
    (if m.getLastD a = a then some x else some ((m ++ r).headD s)) =
      some ((m ++ x :: r).headD s) := by
  cases m with
  | nil => simp
  | cons b t =>
    have he : (b :: t).getLast (by simp) ≠ a := fun e => h (e ▸ List.getLast_mem _)
    simp [List.getLast?_eq_some_getLast (show b :: t ≠ [] by simp), he]

/-- Suppose `a` does not occur in `m`. Take the last element of `l ++ m`, or `s` if that list is
empty, and replace it by `x` when the first element of `m ++ [a]` equals `a`. The result is the
last element of `l ++ x :: m`. Below, `a` is the sentinel or a data cell. -/
private lemma prev_boundary {α : Type u} [DecidableEq α] {a : α} {m : List α}
    (h : a ∉ m) (l : List α) (s x : α) :
    (if some (m.headD a) = some a then some x else some ((l ++ m).getLastD s)) =
      some ((l ++ x :: m).getLastD s) := by
  cases m with
  | nil => simp
  | cons b t =>
    have hba : b ≠ a := by grind
    simp [hba]

private lemma existing_get {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y a : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome)
    (node : Node α (Fin n)) (ha : store.get a = some node) (hxa : x ≠ a) :
    (sentinelInsert store x y hx hy hn hs).ret.get a =
      some { node with
        prev := if ((store.get y).get hy).next = some a then some x else node.prev
        next := if y = a then some x else node.next } := by
  rw [sentinelInsert_get]
  by_cases hya : y = a
  · subst y
    by_cases hp : node.next = some a <;> simp [hxa, ha, hp]
  · by_cases hp : ((store.get y).get hy).next = some a <;>
      simp [hxa, ha, hp, hya]

private lemma new_get {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y : Fin n)
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome)
    (hxy : x ≠ y) (hsx : ((store.get y).get hy).next ≠ some x) :
    (sentinelInsert store x y hx hy hn hs).ret.get x =
      some { (store.get x).get hx with
        next := ((store.get y).get hy).next, prev := some y } := by
  rw [sentinelInsert_get]
  simp [hxy.symm, hsx]

private lemma insert_split_cases {α : Type u} (before after left right : List α)
    (x a : α) (h : before ++ x :: after = left ++ a :: right) :
    (a = x ∧ left = before ∧ right = after) ∨
      (∃ middle, before = left ++ a :: middle ∧ right = middle ++ x :: after) ∨
      (∃ middle, left = before ++ x :: middle ∧ after = middle ++ a :: right) := by
  rcases List.append_eq_append_iff.mp h with ⟨m, hl, hr⟩ | ⟨m, hl, hr⟩ <;>
    cases m <;> simp_all

private lemma headD_ne {α : Type u} (l : List α) (s a : α)
    (hs : s ≠ a) (ha : a ∉ l) : l.headD s ≠ a := by
  cases l <;> grind

private lemma lastD_ne {α : Type u} (l : List α) (s a : α)
    (hs : s ≠ a) (ha : a ∉ l) : l.getLastD s ≠ a := by
  have := List.getLastD_mem_cons (l := l) (a := s)
  grind

/-- **Sentinel insertion preserves the circular list.** Let $S$ be a store of $n$ cells, each
empty or holding a node, in which the cells $x$ and $y$ are allocated, the next pointer of $y$ is
not NIL, and the cell it points to is allocated. Suppose $S$ circularly represents the list $L$
of cells with sentinel $s$, that $L$ is the concatenation of lists $B$ and $A$, and that $y$ is
the last element of $B$, or $y = s$ if $B$ is empty. If $x \ne s$ and $x$ does not occur in $L$,
then the store returned by sentinel insertion of $x$ after $y$ circularly represents, with
sentinel $s$, the list consisting of the elements of $B$, then $x$, then the elements of $A$. -/
public theorem sentinelInsert_circular {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y s : Fin n)
    (ids before after : List (Fin n))
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome)
    (hc : CircularRepresents store s ids)
    (hSplit : ids = before ++ after) (hPosition : y = before.getLastD s)
    (hFreshSentinel : x ≠ s) (hFreshData : x ∉ ids) :
    CircularRepresents (sentinelInsert store x y hx hy hn hs).ret s
      (before ++ x :: after) := by
  subst ids
  subst y
  have hxBefore : x ∉ before := fun h => hFreshData (List.mem_append_left after h)
  have hxAfter : x ∉ after := fun h => hFreshData (List.mem_append_right before h)
  have hsBefore : s ∉ before := fun h => hc.2.1 (List.mem_append_left after h)
  have hsAfter : s ∉ after := fun h => hc.2.1 (List.mem_append_right before h)
  obtain ⟨previous, hPrevious, hNext⟩ := circular_next_boundary store s before after hc
  have hPreviousGet : (store.get (before.getLastD s)).get hy = previous :=
    Option.some.inj ((Option.some_get hy).trans hPrevious)
  have hNextEq : ((store.get (before.getLastD s)).get hy).next =
      some (after.headD s) := by rw [hPreviousGet]; exact hNext
  refine ⟨List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hFreshData, hc.1⟩), ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hsBefore, hFreshSentinel.symm, hsAfter⟩
  · obtain ⟨node, hNode, hNodeNext, hNodePrev⟩ := hc.2.2.1
    have hg := existing_get store x (before.getLastD s) s hx hy hn hs node hNode
      hFreshSentinel
    rw [hNextEq] at hg
    refine ⟨_, hg, ?_, ?_⟩
    · simpa only [hNodeNext] using next_boundary hsBefore after s x
    · simpa only [hNodePrev] using prev_boundary hsAfter before s x
  · intro left a right hCut
    rcases insert_split_cases before after left right x a hCut with
      ⟨hax, hleft, hright⟩ | ⟨middle, hBefore, hRight⟩ | ⟨middle, hLeft, hAfter⟩
    · subst a
      subst left
      subst right
      have hxy : x ≠ before.getLastD s :=
        (lastD_ne before s x hFreshSentinel.symm hxBefore).symm
      have hnx : ((store.get (before.getLastD s)).get hy).next ≠ some x := by
        rw [hNextEq]
        exact fun he => headD_ne after s x hFreshSentinel.symm hxAfter
          (Option.some.inj he)
      refine ⟨_, new_get store x (before.getLastD s) hx hy hn hs hxy hnx, rfl, hNextEq⟩
    · subst before
      subst right
      obtain ⟨node, hNode, hPrev, hSucc⟩ := hc.2.2.2 left a (middle ++ after)
        (by simp only [List.append_assoc, List.cons_append])
      have hd := List.nodup_middle.mp (show (left ++ a :: (middle ++ after)).Nodup by
        simpa only [List.append_assoc, List.cons_append] using hc.1)
      have ha := (List.nodup_cons.mp hd).1
      have hxa : x ≠ a := by grind
      have hza := headD_ne after s a (by grind) (by grind)
      have hg := existing_get store x ((left ++ a :: middle).getLastD s) a hx hy hn hs
        node hNode hxa
      rw [hNextEq] at hg
      refine ⟨_, hg, ?_, ?_⟩
      · simp only [hza, Option.some.injEq, ↓reduceIte, hPrev]
      · have hm : a ∉ middle := by grind
        have he : (left ++ a :: middle).getLastD s = middle.getLastD a := by
          simp [List.getLast?_cons]
        simpa only [he, hSucc] using next_boundary hm after s x
    · subst left
      subst after
      obtain ⟨node, hNode, hPrev, hSucc⟩ := hc.2.2.2 (before ++ middle) a right
        (by simp only [List.append_assoc])
      have hd := List.nodup_middle.mp (show ((before ++ middle) ++ a :: right).Nodup by
        simpa only [List.append_assoc] using hc.1)
      have ha := (List.nodup_cons.mp hd).1
      have hxa : x ≠ a := by grind
      have hya := lastD_ne before s a (by grind) (by grind)
      have hg := existing_get store x (before.getLastD s) a hx hy hn hs node hNode hxa
      rw [hNextEq] at hg
      refine ⟨_, hg, ?_, ?_⟩
      · have hm : a ∉ middle := by grind
        have he : (middle ++ a :: right).headD s = middle.headD a := by cases middle <;> rfl
        simpa only [he, hPrev] using prev_boundary hm before s x
      · simp only [hya, ↓reduceIte, hSucc]


/-- **Sentinel insertion preserves a disjoint circular list.** Let $S$ be a store of $n$
cells, each empty or holding a node, in which the cells $x$ and $y$ are allocated, the next
pointer of $y$ is not NIL, and the cell it points to is allocated. Suppose $S$ circularly
represents the list $L$ with sentinel $s$, that $L$ is the concatenation of lists $B$ and $A$,
and that $y$ is the last element of $B$, or $y = s$ if $B$ is empty. Suppose $S$ also circularly
represents the list $M$ with sentinel $t$, that no cell among $s$ and the elements of $L$ equals
$t$ or an element of $M$, and that $x \ne t$ and $x$ does not occur in $M$. Then the store
returned by sentinel insertion of $x$ after $y$ still circularly represents $M$ with sentinel
$t$. -/
public theorem sentinelInsert_disjoint_circular {α : Type u} {n : Nat}
    (store : Vector (Option (Node α (Fin n))) n) (x y s t : Fin n)
    (ids before after other : List (Fin n))
    (hx : (store.get x).isSome) (hy : (store.get y).isSome)
    (hn : ((store.get y).get hy).next.isSome)
    (hs : ∀ z, ((store.get y).get hy).next = some z → (store.get z).isSome)
    (hc : CircularRepresents store s ids)
    (hSplit : ids = before ++ after) (hPosition : y = before.getLastD s)
    (hcOther : CircularRepresents store t other)
    (hDisjoint : List.Disjoint (s :: ids) (t :: other))
    (hFreshSentinel : x ≠ t) (hFreshData : x ∉ other) :
    CircularRepresents (sentinelInsert store x y hx hy hn hs).ret t other := by
  subst ids
  subst y
  obtain ⟨previous, hPrevious, hNext⟩ := circular_next_boundary store s before after hc
  have hPreviousGet : (store.get (before.getLastD s)).get hy = previous :=
    Option.some.inj ((Option.some_get hy).trans hPrevious)
  have hNextEq : ((store.get (before.getLastD s)).get hy).next =
      some (after.headD s) := by rw [hPreviousGet]; exact hNext
  have hyMem : before.getLastD s ∈ s :: (before ++ after) := by
    have h := @List.getLastD_mem_cons (Fin n) before s
    simp only [List.mem_cons, List.mem_append] at h ⊢
    tauto
  have hzMem : after.headD s ∈ s :: (before ++ after) := by
    cases after <;> simp
  have hxNone : x ∉ t :: other := by
    simp only [List.mem_cons, not_or]
    exact ⟨hFreshSentinel, hFreshData⟩
  have hFrame : ∀ a ∈ t :: other,
      (sentinelInsert store x (before.getLastD s) hx hy hn hs).ret.get a = store.get a := by
    intro a ha
    apply sentinelInsert_frame
    · exact fun he => hxNone (he.symm ▸ ha)
    · exact fun he => hDisjoint hyMem (he.symm ▸ ha)
    · rw [hNextEq]
      exact fun he => hDisjoint hzMem ((Option.some.inj he).symm ▸ ha)
  refine ⟨hcOther.1, hcOther.2.1, ?_, ?_⟩
  · obtain ⟨node, hNode, hNext, hPrev⟩ := hcOther.2.2.1
    exact ⟨node, (hFrame t List.mem_cons_self).trans hNode, hNext, hPrev⟩
  · intro left a right hCut
    obtain ⟨node, hNode, hPrev, hNext⟩ := hcOther.2.2.2 left a right hCut
    have ha : a ∈ t :: other := by
      simp only [hCut, List.mem_cons, List.mem_append]
      tauto
    exact ⟨node, (hFrame a ha).trans hNode, hPrev, hNext⟩


end

end Cslib.Algorithms.Lean.DoublyLinkedList
