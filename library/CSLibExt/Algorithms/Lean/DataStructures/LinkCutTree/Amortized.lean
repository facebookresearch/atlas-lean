/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree.PreferredPathMachine
import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree.Amortized.WeightedZipper
import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree.Amortized.ParentEdit
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log

/-!
# Logarithmic amortized cost of link-cut trees

For a monoid of weights, every legal history starting from the empty forest has a pointer
execution with the specified answers, final representation and logarithmic amortized work.

## References

* [E. Demaine, *6.851 Advanced Data Structures, Lecture 19* (§§2–4)][demaine2012advancedds19]
-/

namespace Cslib.Algorithms.Lean.LinkCutTree.SplayForest.Analysis

open SplayTree (BottomUpFrame bottomUpSplayAux)

variable {M : Type} [Monoid M]

-- Storage, rotations and the pointer splay loop

private abbrev Tree := BinaryTree Nat

private abbrev root (t : Tree) := SplayTree.root? t

private abbrev keys (t : Tree) := BinarySearchTree.inorder t

private def value (w : Nat → M) : Tree → M
  | .nil => 1
  | .node x l r => value w l * w x * value w r

private def row (w : Nat → M) (u : Option Nat) (x : Nat) (l r : Tree) : Cell M :=
  ⟨root l, root r, u, w x, value w (.node x l r)⟩

private def Image (h : Heap M) (w : Nat → M) (u : Option Nat) : Tree → Prop
  | .nil => True
  | .node x a b => x < h.cells.size ∧ h.cell x = row w u x a b ∧
      Image h w (some x) a ∧ Image h w (some x) b

private theorem cache_image {h : Heap M} {w : Nat → M} {u t} (ht : Image h w u t) :
    h.cached (root t) = value w t := by
  cases t with
  | nil => rfl
  | node x a b => change (h.cell x).summary = _; rw [ht.2.1]; rfl

private theorem image_iff {h : Heap M} {w : Nat → M} {u : Option Nat} {t : Tree} :
    Image h w u t ↔ Stores h w u t := by
  induction t generalizing u with
  | nil => rfl
  | node x a b iha ihb =>
    constructor
    · rintro ⟨hx, cell, ha, hb⟩
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      rw [cell, cache_image ha, cache_image hb]
      exact ⟨hx, rfl, rfl, rfl, rfl, rfl, iha.mp ha, ihb.mp hb⟩
    · rintro ⟨hx, up, left, right, weight, summary, ha, hb⟩
      have ia := iha.mpr ha
      have ib := ihb.mpr hb
      have ca := cache_image ia
      have cb := cache_image ib
      rw [ca, cb] at summary
      refine ⟨hx, ?_, ia, ib⟩
      cases ec : h.cell x with
      | mk l r u' wt sm => simp_all [row, value, root]

private theorem root_mem_keys {t : Tree} {i : Nat} (ht : some i = root t) : i ∈ keys t := by
  cases t <;> simp_all [root, SplayTree.root?, keys]

private theorem root_in_bounds {h : Heap M} {w u t} (ht : Image h w u t) :
    ∀ i ∈ root t, i < h.cells.size := by
  cases t with
  | nil => simp [root, SplayTree.root?]
  | node x a b => simpa [root, SplayTree.root?] using ht.1

private theorem image_frame {h g : Heap M} {w u t} (st : Image h w u t)
    (size : g.cells.size = h.cells.size) (eq : ∀ j ∈ keys t, g.cell j = h.cell j) : Image g w u
        t := by
  induction t generalizing u with
  | nil => trivial
  | node x a b iha ihb =>
    obtain ⟨hx, ex, ha, hb⟩ := st
    simp only [keys, BinarySearchTree.inorder_node, List.mem_append, List.mem_cons] at eq
    exact ⟨size ▸ hx, (eq _ (Or.inr (Or.inl rfl))).trans ex,
      iha ha (fun j hj => eq j (Or.inl hj)), ihb hb (fun j hj => eq j (Or.inr (Or.inr hj)))⟩

private def join (d : Bool) (x : Nat) (a b : Tree) : Tree :=
  if d then .node x b a else .node x a b

private def rowD (w : Nat → M) (u : Option Nat) (d : Bool) (x : Nat) (a b : Tree) :=
  if d then row w u x b a else row w u x a b

private theorem image_join {h : Heap M} {w u d x a b} : Image h w u (join d x a b) ↔
    x < h.cells.size ∧ h.cell x = rowD w u d x a b ∧ Image h w (some x) a ∧
        Image h w (some x) b := by
  cases d <;> simp only [join, rowD, Bool.false_eq_true, ite_false, ite_true, Image]; tauto

private theorem join_mem {j x : Nat} {a b : Tree} {d} : j ∈ keys (join d x a b) ↔
    j = x ∨ j ∈ keys a ∨ j ∈ keys b := by
  cases d <;> simp [join, keys] <;> tauto

private theorem join_root (d : Bool) (x : Nat) (a b : Tree) : root (join d x a b) = some x := by
  cases d <;> rfl

private theorem join_nodup {x : Nat} {a b : Tree} {d} (hn : (keys (join d x a b)).Nodup) :
    x ∉ keys a ∧ x ∉ keys b ∧ (keys a).Nodup ∧ (keys b).Nodup ∧ List.Disjoint (keys a) (keys b) :=
        by
  cases d <;> simp [join, keys, List.nodup_append, List.Disjoint] at hn ⊢ <;> grind

private def reconnect (h : Heap M) (q : Option (Nat × Bool)) (x : Nat) : Heap M :=
  match q with
  | some (g, false) => h.writeAt g {h.cell g with left := some x}
  | some (g, true) => h.writeAt g {h.cell g with right := some x}
  | none => h

private def updated (h : Heap M) (q : Option (Nat × Bool)) (x j : Nat) : Cell M :=
  match q with
  | none => h.cell j
  | some (g, d) => if j = g then
      if d then {h.cell j with right := some x} else {h.cell j with left := some x}
    else h.cell j

private theorem write_cell (h : Heap M) {i : Nat} (hi : i < h.cells.size) (c : Cell M) (j : Nat) :
    (h.writeAt i c).cell j = if j = i then c else h.cell j := by
  by_cases hj : j = i
  · subst j; simp [Heap.writeAt, Heap.cell, hi]
  · simp [Heap.writeAt, Heap.cell, hj, Ne.symm hj]

private theorem reconnect_cell (h : Heap M) (q : Option (Nat × Bool)) (x j : Nat)
    (hg : ∀ g d, q = some (g, d) → g < h.cells.size) : (reconnect h q x).cell j =
        updated h q x j := by
  rcases q with _ | ⟨g, d⟩
  · rfl
  · have hi := hg g d rfl
    cases d <;> by_cases hj : j = g <;> simp [reconnect, updated, write_cell h hi, hj]

private theorem external_cell {h : Heap M} {q x j} (absent : ∀ g d, q = some (g, d) → g ≠ j) :
    updated h q x j = h.cell j := by
  rcases q with _ | ⟨g, d⟩
  · rfl
  · simp [updated, (absent g d rfl).symm]

private def shiftUp (c : Cell M) (u : Option Nat) := {c with up := u}

private theorem setUp_cell (h : Heap M) (t u : Option Nat) (ht : ∀ i ∈ t, i < h.cells.size)
    (j : Nat) :
    (h.setUp t u).cell j = if some j = t then shiftUp (h.cell j) u else h.cell j := by
  cases t with
  | none => simp [Heap.setUp]
  | some i => by_cases hj : j = i <;> simp [Heap.setUp, write_cell h (ht i rfl), hj, shiftUp]

private def fix (h : Heap M) (i : Nat) : Cell M :=
  let c := h.cell i
  {c with summary := h.cached c.left * c.weight * h.cached c.right}

private theorem pull_cell (h : Heap M) {i : Nat} (hi : i < h.cells.size) (j : Nat) :
    (h.pull i).cell j = if j = i then fix h i else h.cell j := write_cell h hi _ j

private theorem image_shift {h g : Heap M} {w u v t} (ht : Image h w u t) (nd : (keys t).Nodup)
    (sz : g.cells.size = h.cells.size)
    (eq : ∀ j ∈ keys t, g.cell j = if some j = root t then shiftUp (h.cell j) v else h.cell j) :
    Image g w v t := by
  cases t with
  | nil => trivial
  | node x a b =>
    obtain ⟨hx, cell, ha, hb⟩ := ht
    obtain ⟨na, nb, _, _, _⟩ := join_nodup (d := false) (x := x) (a := a) (b := b) nd
    have ins := fun j => (join_mem (j := j) (x := x) (d := false) (a := a) (b := b)).mpr
    refine ⟨sz ▸ hx, ?_, image_frame ha sz ?_, image_frame hb sz ?_⟩
    · rw [eq _ (ins _ (.inl rfl)), cell]; simp [root, SplayTree.root?, shiftUp, row]
    · intro j hj
      have ne : j ≠ x := fun e => na (e ▸ hj)
      simpa [root, SplayTree.root?, ne] using eq j (ins _ (.inr (.inl hj)))
    · intro j hj
      have ne : j ≠ x := fun e => nb (e ▸ hj)
      simpa [root, SplayTree.root?, ne] using eq j (ins _ (.inr (.inr hj)))

private def patch (h : Heap M) (q : Option (Nat × Bool)) (x p : Nat) (t : Option Nat)
    (a b : Cell M) : Heap M := ((((reconnect h q x).setUp t (some p)).writeAt p b).writeAt x a)

private theorem reconnect_size (h : Heap M) (q : Option (Nat × Bool)) (x : Nat) :
    (reconnect h q x).cells.size = h.cells.size := by
  rcases q with _ | ⟨g, d⟩
  · rfl
  · cases d <;> simp [reconnect, Heap.writeAt]

private theorem setUp_size (h : Heap M) (t u : Option Nat) :
    (h.setUp t u).cells.size = h.cells.size := by cases t <;> simp [Heap.setUp, Heap.writeAt]

private theorem patch_size (h : Heap M) (q : Option (Nat × Bool)) (x p : Nat) (t : Option Nat)
    (a b : Cell M) : (patch h q x p t a b).cells.size = h.cells.size := by
  simp [patch, Heap.writeAt, setUp_size, reconnect_size]

private theorem patch_cell (h : Heap M) (q : Option (Nat × Bool)) (x p : Nat) (t : Option Nat)
    (a b : Cell M) (hx : x < h.cells.size) (hp : p < h.cells.size)
    (hg : ∀ g e, q = some (g, e) → g < h.cells.size) (ht : ∀ i ∈ t, i < h.cells.size) (j : Nat) :
    (patch h q x p t a b).cell j = if j = x then a else if j = p then b else
      let c := updated h q x j
      if some j = t then shiftUp c (some p) else c := by
  let h₁ := reconnect h q x
  let h₂ := h₁.setUp t (some p)
  change ((h₂.writeAt p b).writeAt x a).cell j = _
  have s₁ : h₁.cells.size = h.cells.size := reconnect_size ..
  have s₂ : h₂.cells.size = h.cells.size := (setUp_size ..).trans s₁
  rw [write_cell _ (by simpa [Heap.writeAt, s₂] using hx), write_cell _ (s₂ ▸ hp)]
  rw [show h₂.cell j = _ from setUp_cell h₁ t (some p) (s₁ ▸ ht) j,
    show h₁.cell j = _ from reconnect_cell h q x j hg]

private theorem pull_other (h : Heap M) (i j : Nat) (hj : j ≠ i) : (h.pull i).cell j = h.cell j :=
    by
  simp [Heap.pull, Heap.writeAt, Heap.cell, Ne.symm hj]

private theorem pull_image {h : Heap M} {w u d x a b} {s : M}
    (hx : x < h.cells.size) (e : h.cell x = { rowD w u d x a b with summary := s })
    (ha : Image h w (some x) a) (hb : Image h w (some x) b) (na : x ∉ keys a) (nb : x ∉ keys b) :
    Image (h.pull x) w u (join d x a b) := by
  have sz : (h.pull x).cells.size = h.cells.size := by simp [Heap.pull, Heap.writeAt]
  apply image_join.mpr
  refine ⟨sz ▸ hx, ?_, image_frame ha sz (fun j hj => pull_other h _ _ (fun eq => na (eq ▸ hj))),
    image_frame hb sz (fun j hj => pull_other h _ _ (fun eq => nb (eq ▸ hj)))⟩
  simp only [pull_cell _ hx, ite_true]
  cases d <;> simp [fix, e, rowD, row, value, cache_image ha, cache_image hb]

private theorem image_tick {h : Heap M} {w u t} (ht : Image h w u t) : Image h.tick w u t :=
  image_frame ht rfl (fun _ _ => rfl)

private theorem keys_zig (d : Bool) (x p : Nat) (a b c : Tree) :
    keys (join d x a (join d p b c)) = keys (join d p (join d x a b) c) := by
  cases d <;> simp [join, keys, List.append_assoc]

private theorem value_zig (w : Nat → M) (d : Bool) (x p : Nat) (a b c : Tree) :
    value w (join d x a (join d p b c)) = value w (join d p (join d x a b) c) := by
  cases d <;> simp [join, value, mul_assoc]

private theorem rotate_image {h : Heap M} {w : Nat → M} {u x p d a b c}
    (ht : Image h w u (join d p (join d x a b) c)) (nd : (keys (join d p (join d x a b) c)).Nodup)
    (ext : ∀ g side, h.parentSide p = some (g, side) →
      g < h.cells.size ∧ g ∉ keys (join d p (join d x a b) c)) :
    Image (h.rotate x p d) w u (join d x a (join d p b c)) ∧
    ∀ j ∉ keys (join d p (join d x a b) c), (h.rotate x p d).cell j = updated h (h.parentSide p) x
        j := by
  let X := join d x a b
  let P := join d p b c
  let T := join d p X c
  let αx := {rowD w u d x a P with summary := value w X}
  let αp := {rowD w (some x) d p b c with summary := value w T}
  let g := patch h (h.parentSide p) x p (root b) αx αp
  obtain ⟨hp, ep, ix, ic⟩ := image_join.mp ht
  obtain ⟨hx, ex, ia, ib⟩ := image_join.mp ix
  have num : g.cells.size = h.cells.size := patch_size ..
  have op : h.rotate x p d = ((g.pull p).pull x).tick := by
    rcases e : h.parentSide p with _ | ⟨k, f⟩
    · cases d <;> simp [Heap.rotate, g, patch, reconnect, αx, αp, rowD, row, join, X, P, T, ex, ep,
        root, SplayTree.root?, e]
    · cases f <;> cases d <;> simp [Heap.rotate, g, patch, reconnect, αx, αp, rowD, row, join,
        X, P, T, ex, ep, root, SplayTree.root?, e]
  have raw := patch_cell h (h.parentSide p) x p (root b) αx αp hx hp
    (fun k e he => (ext k e he).1) (root_in_bounds ib)
  have nd' : (keys (join d x a P)).Nodup := keys_zig d x p a b c ▸ nd
  obtain ⟨npx, npc, ndx, _, disxc⟩ := join_nodup nd
  obtain ⟨nxa, nxb, _, ndb, disab⟩ := join_nodup ndx
  obtain ⟨_, nxP, _, ndp, _⟩ := join_nodup nd'
  obtain ⟨npb, _, _, _, disbc⟩ := join_nodup ndp
  have xp : x ≠ p := fun eq => npx (join_mem.mpr (.inl eq.symm))
  have npa : p ∉ keys a := fun hj => npx (join_mem.mpr (.inr (.inl hj)))
  have nxc : x ∉ keys c := fun hj => nxP (join_mem.mpr (.inr (.inr hj)))
  have within (j : Nat) (hj : j ∈ keys T) : updated h (h.parentSide p) x j = h.cell j :=
    external_cell (fun k e he hkj => (ext k e he).2 (hkj ▸ hj))
  have memberA (j : Nat) (ha : j ∈ keys a) : j ∈ keys T :=
    join_mem.mpr (.inr (.inl (join_mem.mpr (.inr (.inl ha)))))
  have memberB (j : Nat) (hb : j ∈ keys b) : j ∈ keys T :=
    join_mem.mpr (.inr (.inl (join_mem.mpr (.inr (.inr hb)))))
  have memberC (j : Nat) (hc : j ∈ keys c) : j ∈ keys T := join_mem.mpr (.inr (.inr hc))
  have ga : Image g w (some x) a := by
    apply image_frame ia num
    intro j hj
    have jx : j ≠ x := fun eq => nxa (eq ▸ hj)
    have jp : j ≠ p := fun eq => npa (eq ▸ hj)
    have jb : some j ≠ root b := fun eq => disab hj (root_mem_keys eq)
    simpa [jx, jp, jb, within _ (memberA _ hj)] using raw j
  have gb : Image g w (some p) b := by
    apply image_shift ib ndb num
    intro j hj
    have jx : j ≠ x := fun eq => nxb (eq ▸ hj)
    have jp : j ≠ p := fun eq => npb (eq ▸ hj)
    simpa [jx, jp, within _ (memberB _ hj)] using raw j
  have gc : Image g w (some p) c := by
    apply image_frame ic num
    intro j hj
    have jx : j ≠ x := fun eq => nxc (eq ▸ hj)
    have jp : j ≠ p := fun eq => npc (eq ▸ hj)
    have jb : some j ≠ root b := fun eq => disbc (root_mem_keys eq) hj
    simpa [jx, jp, jb, within _ (memberC _ hj)] using raw j
  have gP : Image (g.pull p) w (some x) P :=
    pull_image (num ▸ hp) (by simpa [xp.symm] using raw p) gb gc npb npc
  have sz : (g.pull p).cells.size = g.cells.size := by simp [Heap.pull, Heap.writeAt]
  have ga' := image_frame ga sz (fun j hj => pull_other g p j (fun eq => npa (eq ▸ hj)))
  have gX : Image ((g.pull p).pull x) w u (join d x a P) := by
    refine pull_image (s := value w X) (sz ▸ num ▸ hx) ?_ ga' gP nxa nxP
    rw [pull_other g p x xp]; simpa using raw x
  rw [op]
  refine ⟨image_tick gX, ?_⟩
  intro j hj
  have jx : j ≠ x := fun eq => hj (join_mem.mpr (.inr (.inl (join_mem.mpr (.inl eq)))))
  have jp : j ≠ p := fun eq => hj (join_mem.mpr (.inl eq))
  have jb : some j ≠ root b := fun eq => hj (memberB _ (root_mem_keys eq))
  change ((g.pull p).pull x).cell j = _
  rw [pull_other _ x _ jx, pull_other _ p _ jp]
  simpa [jx, jp, jb] using raw j

private abbrev Frame := BottomUpFrame Nat

private def fk : Frame → Nat | .left p _ | .right p _ => p

private def fd : Frame → Bool | .left _ _ => false | .right _ _ => true

private def sib : Frame → Tree | .left _ t | .right _ t => t

private def enclose (f : Frame) (t : Tree) := join (fd f) (fk f) t (sib f)

private def assemble (t : Tree) : List Frame → Tree
  | [] => t
  | f :: fs => assemble (enclose f t) fs

private def parentAt (u : Option Nat) : List Frame → Option Nat
  | [] => u
  | f :: _ => some (fk f)

private def spot : List Frame → Option (Nat × Bool)
  | [] => none
  | f :: _ => some (fk f, fd f)

private def Boundary (h : Heap M) (u : Option Nat) (t : Tree) :=
  ∀ g ∈ u, g ∉ keys t ∧ ∀ j ∈ keys t, (h.cell g).left ≠ some j ∧ (h.cell g).right ≠ some j

private theorem subset_assemble (fs : List Frame) (t : Tree) : keys t ⊆ keys (assemble t fs) := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => exact fun _ hj => ih _ (join_mem.mpr (.inr (.inl hj)))

private theorem extract_image {h : Heap M} {w u fs t} (ih : Image h w u (assemble t fs))
    (nd : (keys (assemble t fs)).Nodup) :
    Image h w (parentAt u fs) t ∧ (keys t).Nodup := by
  induction fs generalizing t with
  | nil => exact ⟨ih, nd⟩
  | cons f fs ind =>
    obtain ⟨im, nod⟩ := ind (t := enclose f t) ih nd
    exact ⟨(image_join.mp im).2.2.1, (join_nodup nod).2.2.1⟩

private theorem up_of_root {h : Heap M} {w u t x} (im : Image h w u t) (rt : root t = some x) :
    (h.cell x).up = u := by
  cases t with
  | nil => cases rt
  | node y l r => change some y = some x at rt; cases rt; rw [im.2.1]; rfl

private theorem parent_at_focus {h : Heap M} {w u fs t x} (im : Image h w u (assemble t fs))
    (nd : (keys (assemble t fs)).Nodup) (bd : Boundary h u (assemble t fs)) (rt : root t = some x) :
    h.parentSide x = spot fs ∧
    ∀ g e, spot fs = some (g, e) → g < h.cells.size ∧ g ∉ keys t := by
  have ⟨sub, _⟩ := extract_image im nd
  have hu := up_of_root sub rt
  have mem := root_mem_keys rt.symm
  cases fs with
  | nil =>
    change (h.cell x).up = u at hu
    refine ⟨?_, by simp [spot]⟩
    cases u with
    | none => simp [Heap.parentSide, hu, spot]
    | some k =>
      obtain ⟨left, right⟩ := (bd k rfl).2 x mem
      simp [Heap.parentSide, hu, spot, left, right]
  | cons f fs =>
    obtain ⟨hi, hd⟩ := extract_image (t := enclose f t) (fs := fs) im nd
    obtain ⟨hb, cell, _, _⟩ := image_join.mp hi
    obtain ⟨nkp, _, _, _, dis⟩ := join_nodup hd
    refine ⟨?_, ?_⟩
    · have notsib : root (sib f) ≠ some x := fun eq => dis mem (root_mem_keys eq.symm)
      cases f <;> simp [parentAt, spot, fd, fk, sib, rowD, row] at hu cell notsib ⊢ <;>
        simp [Heap.parentSide, hu, cell, rt, notsib]
    · rintro g e eq
      obtain ⟨rfl, rfl⟩ : fk f = g ∧ fd f = e := by simpa [spot] using eq
      exact ⟨hb, nkp⟩

private theorem value_enclose {w : Nat → M} {a b : Tree} (f : Frame) (ev : value w a = value w b) :
    value w (enclose f a) = value w (enclose f b) := by cases f <;> simp [enclose, fk, fd, sib,
        join, value, ev]

private theorem keys_enclose {a b : Tree} (f : Frame) (eq : keys a = keys b) :
    keys (enclose f a) = keys (enclose f b) := by
  change BinarySearchTree.inorder a = BinarySearchTree.inorder b at eq
  cases f <;> simp [enclose, fk, fd, sib, join, keys, eq]

private theorem keys_assemble (fs : List Frame) {a b : Tree} (eq : keys a = keys b) :
    keys (assemble a fs) = keys (assemble b fs) := by
  induction fs generalizing a b with
  | nil => exact eq
  | cons f fs ih => exact ih (keys_enclose f eq)

private theorem row_swap {w : Nat → M} {u f t t'} (rt : root t' = root t)
    (val : value w t' = value w t) :
    rowD w u (fd f) (fk f) t' (sib f) = rowD w u (fd f) (fk f) t (sib f) := by
  cases f <;> simp [fd, fk, rowD, row, value, rt, val]

private theorem lift_stable {h g : Heap M} {w u fs t t'} (im : Image h w u (assemble t fs))
    (nd : (keys (assemble t fs)).Nodup) (sz : g.cells.size = h.cells.size)
    (n : Image g w (parentAt u fs) t') (rt : root t' = root t) (val : value w t' = value w t)
    (off : ∀ j ∉ keys t, g.cell j = h.cell j) : Image g w u (assemble t' fs) := by
  induction fs generalizing t t' with
  | nil => exact n
  | cons f fs ih =>
    obtain ⟨mid, nod⟩ := extract_image (t := enclose f t) (fs := fs) im nd
    obtain ⟨hb, cell, _, sibIm⟩ := image_join.mp mid
    obtain ⟨nk, _, _, _, dis⟩ := join_nodup nod
    apply ih (t := enclose f t) (t' := enclose f t') im nd
    · apply image_join.mpr
      exact ⟨sz ▸ hb, (off _ nk).trans (cell.trans (row_swap (f := f) rt val).symm), n,
        image_frame sibIm sz (fun j hj => off j (fun hj' => dis hj' hj))⟩
    · simp [enclose, join_root]
    · exact value_enclose f val
    · exact fun j hj => off j (fun jt => hj (join_mem.mpr (.inr (.inl jt))))

private theorem lift_reconnect {h g : Heap M} {w u fs t t' y} (im : Image h w u (assemble t fs))
    (nd : (keys (assemble t fs)).Nodup) (sz : g.cells.size = h.cells.size)
    (n : Image g w (parentAt u fs) t') (rt : root t' = some y) (val : value w t' = value w t)
    (off : ∀ j ∉ keys t, g.cell j = updated h (spot fs) y j) :
    Image g w u (assemble t' fs) ∧ ∀ j ∉ keys (assemble t fs), g.cell j = h.cell j := by
  cases fs with
  | nil => exact ⟨n, off⟩
  | cons f fs =>
    obtain ⟨mid, nod⟩ := extract_image (t := enclose f t) (fs := fs) im nd
    obtain ⟨hb, cell, _, sibIm⟩ := image_join.mp mid
    obtain ⟨nk, ks, _, _, dis⟩ := join_nodup nod
    have eqCell := off _ nk
    have sib' : Image g w (some (fk f)) (sib f) := by
      refine image_frame sibIm sz fun j hj => ?_
      have ne : j ≠ fk f := fun e => ks (e ▸ hj)
      simpa [spot, updated, ne] using off j (fun jt => dis jt hj)
    have mid' : Image g w (parentAt u fs) (enclose f t') := by
      refine image_join.mpr ⟨sz ▸ hb, ?_, n, sib'⟩
      rw [eqCell]
      cases f <;> simp [spot, updated, fd, fk, rowD, row, value, val, rt] at cell ⊢ <;> simp [cell]
    have out (j) (hj : j ∉ keys (enclose f t)) : g.cell j = h.cell j := by
      have ne : j ≠ fk f := fun e => hj (join_mem.mpr (.inl e))
      simpa [spot, updated, ne] using off j (fun jt => hj (join_mem.mpr (.inr (.inl jt))))
    exact ⟨lift_stable (t := enclose f t) (t' := enclose f t') im nd sz mid'
      (by simp [enclose, join_root]) (value_enclose f val) out,
      fun j hj => out j (fun jt => hj (subset_assemble fs _ jt))⟩

private structure Live (h : Heap M) (w : Nat → M) (u : Option Nat) (t : Tree) : Prop where
  im : Image h w u t
  nd : (keys t).Nodup
  bd : Boundary h u t

private structure Acts (h g : Heap M) (w : Nat → M) (u : Option Nat) (t t' : Tree)
    (k : Nat) : Prop where
  live : Live g w u t'
  sameKeys : keys t' = keys t
  size : g.cells.size = h.cells.size
  work : g.work = h.work + k
  off : ∀ j ∉ keys t, g.cell j = h.cell j

private theorem rotate_counters (h : Heap M) (x p : Nat) (d : Bool) :
    (h.rotate x p d).cells.size = h.cells.size ∧ (h.rotate x p d).work = h.work + 1 := by
  have wk (hh : Heap M) (a b : Option Nat) : (hh.setUp a b).work = hh.work := by cases a <;> rfl
  rcases e : h.parentSide p with _ | ⟨k, f⟩
  · simp [Heap.rotate, e, Heap.tick, Heap.pull, Heap.writeAt, wk, setUp_size]
  · cases f <;> simp [Heap.rotate, e, Heap.tick, Heap.pull, Heap.writeAt, wk, setUp_size]

private theorem rotate_at {h : Heap M} {w u fs x p d a b c}
    (live : Live h w u (assemble (join d p (join d x a b) c) fs)) :
    Acts h (h.rotate x p d) w u (assemble (join d p (join d x a b) c) fs)
      (assemble (join d x a (join d p b c)) fs) 1 := by
  obtain ⟨im, nd, bd⟩ := live
  have ⟨sub, nod⟩ := extract_image im nd
  have ⟨pr, ext⟩ := parent_at_focus im nd bd (join_root ..)
  have ⟨sub', off⟩ := rotate_image sub nod (fun j e he => ext j e (pr ▸ he))
  rw [pr] at off
  obtain ⟨sz, wk⟩ := rotate_counters h x p d
  obtain ⟨im', out⟩ := lift_reconnect im nd sz sub' (join_root ..) (value_zig ..) off
  have eq := keys_assemble fs (keys_zig d x p a b c)
  refine ⟨⟨im', eq ▸ nd, ?_⟩, eq, sz, wk, out⟩
  intro j hj
  obtain ⟨extj, nochild⟩ := bd j hj
  rw [eq, out j extj]; exact ⟨extj, nochild⟩

private theorem act_comp {h g k : Heap M} {w u t t' t'' i j}
    (a : Acts h g w u t t' i) (b : Acts g k w u t' t'' j) : Acts h k w u t t'' (i + j) := by
  refine ⟨b.live, b.sameKeys.trans a.sameKeys, b.size.trans a.size,
    by rw [b.work, a.work, Nat.add_assoc], ?_⟩
  intro v hv
  exact (b.off v (a.sameKeys ▸ hv)).trans (a.off v hv)

private theorem act_tick {h : Heap M} {w u t} (l : Live h w u t) : Acts h h.tick w u t t 1 :=
  ⟨⟨image_tick l.im, l.nd, l.bd⟩, rfl, rfl, rfl, fun _ _ => rfl⟩

private def pairState (a b : Tree) : Frame → Frame → Tree × Tree
  | .left p c, .left z e => (a, .node p b (.node z c e))
  | .left p c, .right z e => (.node z e a, .node p b c)
  | .right p c, .left z e => (.node p c a, .node z b e)
  | .right p c, .right z e => (.node p (.node z e c) a, b)

private def pairHeap (h : Heap M) (x : Nat) (f g : Frame) :=
  if fd f == fd g then (h.rotate (fk f) (fk g) (fd g)).rotate x (fk f) (fd f)
  else (h.rotate x (fk f) (fd f)).rotate x (fk g) (fd g)

private theorem double_move {h : Heap M} {w u fs x a b} (f g : Frame)
    (l : Live h w u (assemble (.node x a b) (f :: g :: fs))) :
    Acts h (pairHeap h x f g) w u (assemble (.node x a b) (f :: g :: fs))
      (assemble (.node x (pairState a b f g).1 (pairState a b f g).2) fs) 2 := by
  cases f with
  | left p c =>
    cases g with
    | left z e =>
      have i := rotate_at (fs := fs) (x := p) (p := z) (d := false) (a := .node x a b) (b :=
          c) (c := e) l
      have j := rotate_at (fs := fs) (x := x) (p := p) (d := false) (a := a) (b := b) (c :=
          .node z c e) i.live
      simp only [pairHeap, fd, BEq.rfl, ↓reduceIte, fk, pairState]
      exact act_comp i j
    | right z e =>
      have i := rotate_at (fs := .right z e :: fs) (x := x) (p := p) (d := false) (a := a) (b :=
          b) (c := c) l
      have j := rotate_at (fs := fs) (x := x) (p := z) (d := true) (a := .node p b c) (b :=
          a) (c := e) i.live
      simp only [pairHeap, fd, beq_true, Bool.false_eq_true, ↓reduceIte, fk, pairState]
      exact act_comp i j
  | right p c =>
    cases g with
    | left z e =>
      have i := rotate_at (fs := .left z e :: fs) (x := x) (p := p) (d := true) (a := b) (b :=
          a) (c := c) l
      have j := rotate_at (fs := fs) (x := x) (p := z) (d := false) (a := .node p c a) (b :=
          b) (c := e) i.live
      simp only [pairHeap, fd, beq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fk,
          pairState]
      exact act_comp i j
    | right z e =>
      have i := rotate_at (fs := fs) (x := p) (p := z) (d := true) (a := .node x a b) (b :=
          c) (c := e) l
      have j := rotate_at (fs := fs) (x := x) (p := p) (d := true) (a := b) (b := a) (c :=
          .node z e c) i.live
      simp only [pairHeap, fd, BEq.rfl, ↓reduceIte, fk, pairState]
      exact act_comp i j

private theorem one_move {h : Heap M} {w u x a b} (f : Frame)
    (l : Live h w u (assemble (.node x a b) [f])) :
    Acts h (h.rotate x (fk f) (fd f)) w u (assemble (.node x a b) [f])
      (bottomUpSplayAux x a b [f]).1 1 := by
  cases f with
  | left p c =>
    exact rotate_at (fs := []) (p := p) (x := x) (d := false) (a := a) (b := b) (c := c) l
  | right p c =>
    exact rotate_at (fs := []) (p := p) (x := x) (d := true) (a := b) (b := a) (c := c) l

private theorem double_aux (x : Nat) (a b : Tree) (f g : Frame) (fs : List Frame) :
    bottomUpSplayAux x a b (f :: g :: fs) =
      let lr := pairState a b f g
      let next := bottomUpSplayAux x lr.1 lr.2 fs
      (next.1, next.2 + 2) := by cases f <;> cases g <;> rfl

private theorem splay_sim {h : Heap M} {w u x a b fs} (l : Live h w u (assemble (.node x a b) fs))
    {fuel : Nat} (enough : fs.length < fuel) : ∃ g, Heap.splayLoop x fuel h = some g ∧
      Acts h g w u (assemble (.node x a b) fs) (bottomUpSplayAux x a b fs).1 ((bottomUpSplayAux x
          a b fs).2 + 1) := by
  induction fuel generalizing h a b fs with
  | zero => omega
  | succ fuel ih =>
    have px := (parent_at_focus l.im l.nd l.bd (rfl : root (.node x a b) = some x)).1
    cases fs with
    | nil => refine ⟨h.tick, ?_, act_tick l⟩; simp [Heap.splayLoop, px, spot]
    | cons f rest =>
      have pp := (parent_at_focus (t := enclose f (.node x a b)) (fs :=
          rest) l.im l.nd l.bd (join_root ..)).1
      change h.parentSide x = some (fk f, fd f) at px
      cases rest with
      | nil =>
        have move := one_move f l
        have done := act_comp move (act_tick move.live)
        refine ⟨(h.rotate x (fk f) (fd f)).tick, by simp [Heap.splayLoop, px, pp, spot], ?_⟩
        cases f <;> exact done
      | cons g fs =>
        have move := double_move f g l
        obtain ⟨k, run, fin⟩ := ih move.live (by simp only [List.length_cons] at enough; omega)
        refine ⟨k, ?_, ?_⟩
        · change h.parentSide (fk f) = some (fk g, fd g) at pp
          simp only [Heap.splayLoop, px, pp]
          by_cases same : fd f = fd g <;> simpa [pairHeap, same] using run
        · rw [double_aux]
          simpa only [Nat.add_comm 2] using act_comp move fin

private theorem image_mem {h : Heap M} {w u t} (im : Image h w u t) {i : Nat} (hi : i ∈ keys t) :
    i < h.cells.size ∧ ∀ j, (h.cell i).left = some j ∨ (h.cell i).right = some j → j ∈ keys t := by
  induction t generalizing u with
  | nil => simp [keys] at hi
  | node x a b iha ihb =>
    obtain ⟨hx, ex, ia, ib⟩ := im
    simp only [keys, BinarySearchTree.inorder_node, List.mem_append, List.mem_cons] at hi ⊢
    rcases hi with hi | rfl | hi
    · obtain ⟨n, e⟩ := iha ia hi
      exact ⟨n, fun j hj => Or.inl (e j hj)⟩
    · refine ⟨hx, ?_⟩
      intro j hj
      rw [ex] at hj
      exact hj.elim (fun e => Or.inl (root_mem_keys e.symm)) (fun e =>
          Or.inr (Or.inr (root_mem_keys e.symm)))
    · obtain ⟨n, e⟩ := ihb ib hi
      exact ⟨n, fun j hj => Or.inr (Or.inr (e j hj))⟩

private theorem live_length {h : Heap M} {w u t} (live : Live h w u t) : (keys t).length ≤
    h.cells.size := by
  have sub : keys t ⊆ List.range h.cells.size := fun _ hi => List.mem_range.mpr (image_mem live.im
      hi).1
  simpa using (List.subperm_of_subset live.nd sub).length_le

private theorem length_assemble (t : Tree) (fs : List Frame) :
    (keys t).length + fs.length ≤ (keys (assemble t fs)).length := by
  induction fs generalizing t with
  | nil => simp [assemble]
  | cons f fs ih =>
    have mid := ih (enclose f t)
    have inc : (keys t).length + 1 ≤ (keys (enclose f t)).length := by
      cases f <;> simp [enclose, fk, fd, sib, join, keys]
    change _ ≤ (keys (assemble (enclose f t) fs)).length
    simp only [List.length_cons]; omega

private theorem assemble_append (t : Tree) (a b : List Frame) :
    assemble t (a ++ b) = assemble (assemble t a) b := by
  induction a generalizing t with
  | nil => rfl
  | cons f fs ih => exact ih _

private theorem focus_exists (t : Tree) (x : Nat) (inT : x ∈ keys t) :
    ∃ a b fs, assemble (.node x a b) fs = t := by
  induction t with
  | nil => simp [keys] at inT
  | node k l r ihl ihr =>
    simp only [keys, BinarySearchTree.inorder_node, List.mem_append, List.mem_cons] at inT
    rcases inT with h | rfl | h
    · obtain ⟨a, b, fs, eq⟩ := ihl h
      exact ⟨a, b, fs ++ [.left k r], by rw [assemble_append, eq]; rfl⟩
    · exact ⟨l, r, [], rfl⟩
    · obtain ⟨a, b, fs, eq⟩ := ihr h
      exact ⟨a, b, fs ++ [.right k l], by rw [assemble_append, eq]; rfl⟩

private theorem aux_root (x : Nat) (a b : Tree) (fs : List Frame) :
    ∃ l r, (bottomUpSplayAux x a b fs).1 = .node x l r := by
  cases fs with
  | nil => exact ⟨_, _, rfl⟩
  | cons f fs =>
    cases fs with
    | nil => cases f <;> exact ⟨_, _, rfl⟩
    | cons g fs => rw [double_aux]; exact aux_root x _ _ fs
termination_by fs.length

private theorem heap_splay {h : Heap M} {w u x a b fs} (l : Live h w u (assemble
    (.node x a b) fs)) :
    ∃ g, h.splay x = some g ∧ Acts h g w u (assemble (.node x a b) fs)
      (bottomUpSplayAux x a b fs).1 ((bottomUpSplayAux x a b fs).2 + 1) := by
  apply splay_sim l
  have h₁ := length_assemble (.node x a b) fs
  have h₂ := live_length l
  omega

private theorem splice_image {h : Heap M} {w u x a b c} (old : Image h w u (.node x a b))
    (suf : Image h w (some x) c) (xn : x ∉ keys a) (xb : x ∉ keys b) (xc : x ∉ keys c) :
    let g := h.splice x (root c)
    Image g w u (.node x a c) ∧ Image g w (some x) b ∧
      (∀ j ≠ x, g.cell j = h.cell j) ∧ g.cells.size = h.cells.size ∧ g.work = h.work + 1 := by
  obtain ⟨hx, cell, ia, ib⟩ := old
  let hh := h.writeAt x {h.cell x with right := root c}
  have size : hh.cells.size = h.cells.size := by simp [hh, Heap.writeAt]
  have off (j : Nat) (n : j ≠ x) : hh.cell j = h.cell j := by simp [hh, write_cell h hx, n]
  have live : Image (hh.pull x) w u (.node x a c) := by
    refine pull_image (d := false) (s := value w (.node x a b)) (size ▸ hx) ?_
      (image_frame ia size (fun j hj => off j (fun e => xn (e ▸ hj))))
      (image_frame suf size (fun j hj => off j (fun e => xc (e ▸ hj)))) xn xc
    simp [hh, write_cell h hx, cell, rowD, row]
  have sz : (h.splice x (root c)).cells.size = h.cells.size := by
    simp [Heap.splice, Heap.tick, Heap.pull, Heap.writeAt]
  have unchanged (j : Nat) (ne : j ≠ x) : (h.splice x (root c)).cell j = h.cell j :=
    (pull_other hh x j ne).trans (off j ne)
  exact ⟨image_tick live, image_frame ib sz (fun j hj => unchanged j (fun e => xb (e ▸ hj))),
    unchanged, sz, rfl⟩

-- Heap sizes and operation charges

private theorem splayLoop_size {x fuel : Nat} {h g : Heap M} (hr : Heap.splayLoop x fuel h =
    some g) :
    g.cells.size = h.cells.size := by
  induction fuel generalizing h with
  | zero => simp [Heap.splayLoop] at hr
  | succ fuel ih =>
    unfold Heap.splayLoop at hr
    split at hr
    · cases hr; rfl
    · rename_i p d he
      split at hr
      · cases hr; exact (rotate_counters ..).1
      · split at hr <;> exact (ih hr).trans ((rotate_counters ..).1.trans (rotate_counters ..).1)

private theorem exposeLoop_size {v fuel x : Nat} {u : Option Nat} {h g : Heap M}
    (hr : Heap.exposeLoop v fuel h x u = some g) : g.cells.size = h.cells.size := by
  induction fuel generalizing x u h with
  | zero => simp [Heap.exposeLoop] at hr
  | succ fuel ih =>
    cases es : h.splay x with
    | none => simp [Heap.exposeLoop, es] at hr
    | some f =>
      cases e : (f.cell x).up with
      | none =>
        simp only [Heap.exposeLoop, es, Option.bind_eq_bind, Option.bind_some, e] at hr
        have sz := splayLoop_size (show Heap.splayLoop v _ _ = some g from hr)
        simpa [Heap.splice, Heap.tick, Heap.pull, Heap.writeAt, splayLoop_size es] using sz
      | some y =>
        simp only [Heap.exposeLoop, es, Option.bind_eq_bind, Option.bind_some, e] at hr
        have sz := ih hr
        simpa [Heap.splice, Heap.tick, Heap.pull, Heap.writeAt, splayLoop_size es] using sz

-- Integer ranks

private def pair (a b : BinaryTree Nat) : BottomUpFrame Nat → BottomUpFrame Nat →
    BinaryTree Nat × BinaryTree Nat
  | .left p c, .left g d => (a, .node p b (.node g c d))
  | .left p c, .right g d => (.node g d a, .node p b c)
  | .right p c, .left g d => (.node p c a, .node g b d)
  | .right p c, .right g d => (.node p (.node g d c) a, b)

private theorem aux_access (w : Nat → Nat) (hw : ∀ i, 0 < w i) (x : Nat)
    (a b : BinaryTree Nat) (path : List (BottomUpFrame Nat)) :
    let t := BinaryTree.node x a b
    let u := plug t path
    let (v, k) := bottomUpSplayAux x a b path
    mass w v = mass w u ∧ k + 3 * pot w v + 8 * (mass w t).log2 ≤
      1 + 3 * pot w u + 8 * (mass w u).log2 := by
  obtain ⟨out, rfl, hm, hc, _⟩ := rankedSplay w hw x a b path
  exact ⟨hm, hc⟩

private theorem aux_rotations (x : Nat) (a b : BinaryTree Nat) (path : List (BottomUpFrame Nat)) :
    (bottomUpSplayAux x a b path).2 = path.length := by
  obtain ⟨out, rfl, _, _, hc⟩ := rankedSplay (fun _ => 1) (fun _ => by decide) x a b path
  exact hc

-- Fresh vertices and the leftmost walk

private theorem cached_extend {h g : Heap M} (cells : ∀ i < h.cells.size, g.cell i = h.cell i)
    {w : Nat → M} {t : BinaryTree Nat} {u} (ht : Stores h w u t) :
    g.cached (SplayTree.root? t) = h.cached (SplayTree.root? t) := by
  cases t with
  | nil => rfl
  | node x l r => change (g.cell x).summary = _; rw [cells x ht.1]; rfl

private theorem stores_extend {h g : Heap M} {w w' : Nat → M}
    (sz : h.cells.size ≤ g.cells.size) (cells : ∀ i < h.cells.size, g.cell i = h.cell i)
    (weights : ∀ i < h.cells.size, w' i = w i) {t : BinaryTree Nat} {u}
    (ht : Stores h w u t) : Stores g w' u t := by
  induction t generalizing u with
  | nil => trivial
  | node x l r ihl ihr =>
    obtain ⟨hx, hu, hl, hr, hw, hc, sl, sr⟩ := ht
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [cells x hx, weights x hx, cached_extend cells sl, cached_extend cells sr]
    exact ⟨hx.trans_le sz, hu, hl, hr, hw, hc, ihl sl, ihr sr⟩

private def grow (h : Heap M) : Heap M := ⟨h.cells.push singletonCell, h.work + 1⟩

private def growSpec (s : Spec M) : Spec M :=
  ⟨{s.trees with forest := .node s.count [] :: s.trees.forest}, s.count + 1,
    Function.update s.weight s.count 1⟩

private theorem singleton_represented {h : Heap M} {s : Spec M} (hs : Represents h s) :
    Represents (grow h) (growSpec s) := by
  obtain ⟨valid, count, mem, weights, paths⟩ := hs
  obtain ⟨nd, pn, pe, pu⟩ := valid
  have fresh : ¬s.trees.Mem s.count := by simp [mem]
  have oldCell (i : Nat) (hi : i < h.cells.size) : (grow h).cell i = h.cell i := by
    simp [grow, Heap.cell, Array.getElem?_push_lt hi, getElem?_pos h.cells i hi]
  have newCell : (grow h).cell s.count = singletonCell := by simp [grow, Heap.cell, ← count]
  have oldW (i : Nat) (hi : i < h.cells.size) : (growSpec s).weight i = s.weight i := by
    rw [count] at hi
    simp [growSpec, Function.update_of_ne hi.ne]
  refine ⟨⟨?_, pn, ?_, pu⟩, by simp [grow, growSpec, count], ?_, ?_, ?_⟩
  · simpa [growSpec, EulerTourTree.Tree.vertices_node, List.mem_flatMap, State.Mem, nd] using fresh
  · intro e he
    obtain ⟨t, ht, hp⟩ := pe e he
    exact ⟨t, List.mem_cons_of_mem _ ht, hp⟩
  · intro x
    have he : (growSpec s).trees.Mem x ↔ x = s.count ∨ s.trees.Mem x := by
      simp [growSpec, State.Mem, EulerTourTree.Tree.vertices_node]
    rw [he, mem]; change _ ↔ x < s.count + 1; omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [growSpec]
    · have hr : t.root ∈ t.vertices := by cases t; simp [EulerTourTree.Tree.vertices_node]
      rw [oldW _ (count ▸ (mem _).mp ⟨t, ht, hr⟩), weights _ ht]
  · intro p hp
    have hps : (growSpec s).trees.paths = [s.count] :: s.trees.paths := by
      simp [growSpec, State.paths, treePaths, decomp, decomp.decompList]
    rw [hps, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨.node s.count .nil .nil, none, rfl, ?_, .node s.count [], List.mem_cons_self,
        s.count, rfl, rfl⟩
      have size : s.count < (grow h).cells.size := by simp [grow, count]
      simp [Stores, newCell, Heap.cached, SplayTree.root?, singletonCell, growSpec, size]
    · obtain ⟨t, u, ord, st, tree, htree, a, ha, rel⟩ := paths _ hp
      refine ⟨t, u, ord, stores_extend (by simp [grow]) oldCell oldW st, tree,
        List.mem_cons_of_mem _ htree, a, ha, rel⟩

private theorem makeTree_refines {h : Heap M} {s : Spec M} (hs : Represents h s) :
    step h .makeTree = some (grow h, .vertex s.count) ∧
    specStep s .makeTree = some (growSpec s, .vertex s.count) ∧
    Represents (grow h) (growSpec s) ∧ (grow h).work = h.work + 1 := by
  refine ⟨?_, rfl, singleton_represented hs, rfl⟩
  rw [← hs.2.1]; rfl

private def firstOnLeft (x : Nat) : BinaryTree Nat → Nat × Nat
  | .nil => (x, 0)
  | .node y a _ => let (z, d) := firstOnLeft y a; (z, d + 1)

private theorem walk_stored {w : Nat → M} {x : Nat} {l r : BinaryTree Nat} {u : Option Nat}
    {h : Heap M} {fuel : Nat} (st : Stores h w u (.node x l r)) (hf : (firstOnLeft x l).2 < fuel) :
    Heap.walkLeft fuel h x = some ({ h with work := h.work + (firstOnLeft x l).2 + 1 },
      (firstOnLeft x l).1) := by
  induction l generalizing h fuel x r u with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => simp [Heap.walkLeft, st.2.2.1, SplayTree.root?, Heap.tick, firstOnLeft]
  | node y a b ih _ =>
    cases fuel with
    | zero => omega
    | succ f =>
      have sl := st.2.2.2.2.2.2.1
      have ts : Stores h.tick w (some x) (.node y a b) :=
        stores_extend (h := h) (g := h.tick) (le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) sl
      have fd : (firstOnLeft y a).2 < f := by simp [firstOnLeft] at hf; omega
      simpa [Heap.walkLeft, st.2.2.1, SplayTree.root?, firstOnLeft, Heap.tick, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih ts fd

private theorem first_info (x : Nat) (l r : BinaryTree Nat) :
    (BinarySearchTree.inorder (.node x l r)).head? = some (firstOnLeft x l).1 ∧
    (firstOnLeft x l).2 < (BinarySearchTree.inorder (.node x l r)).length := by
  induction l generalizing x r with
  | nil => simp [firstOnLeft]
  | node y a b ih _ =>
    obtain ⟨head, bound⟩ := ih y b
    rw [BinarySearchTree.inorder_node]
    constructor
    · simp only [List.head?_append, head, firstOnLeft]; rfl
    · simp only [firstOnLeft, List.length_append, List.length_cons]; omega

-- Summing costs along a history

private theorem count_step {s s' : Spec M} {op : Call M} {a : Answer M}
    (hs : specStep s op = some (s', a)) : s.count ≤ s'.count := by
  cases op <;> simp [specStep, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at hs <;>
    grind

private theorem budget_mono {s s' : Spec M} (hs : s.count ≤ s'.count) (c n : Nat) :
    c * n * (1 + s.count.log2) ≤ c * n * (1 + s'.count.log2) := by
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hs

private theorem replay_budget (C : Nat) (valid : Heap M → Spec M → Prop)
    (potential : Heap M → Spec M → Nat)
    (localStep : ∀ {h s s' a} (op : Call M), valid h s → specStep s op = some (s', a) →
      ∃ h', step h op = some (h', a) ∧ valid h' s' ∧
        h'.work + potential h' s' ≤ h.work + potential h s + C * (1 + s'.count.log2))
    {h : Heap M} {s t : Spec M} {ans : List (Answer M)} (ops : List (Call M))
    (hv : valid h s) (hs : replay specStep s ops = some (t, ans)) :
    s.count ≤ t.count ∧ ∃ h', replay step h ops = some (h', ans) ∧ valid h' t ∧
      h'.work + potential h' t ≤ h.work + potential h s + C * ops.length * (1 + t.count.log2) := by
  induction ops generalizing h s t ans with
  | nil =>
    simp only [replay, Option.some.injEq, Prod.mk.injEq, List.nil_eq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨le_rfl, h, rfl, hv, by simp⟩
  | cons op ops ih =>
    cases e : specStep s op with
    | none => simp [replay, e] at hs
    | some sa =>
      obtain ⟨u, a⟩ := sa
      cases r : replay specStep u ops with
      | none => simp [replay, e, r] at hs
      | some res =>
        obtain ⟨v, bs⟩ := res
        simp only [replay, e, Option.pure_def, Option.bind_eq_bind, Option.bind_some, r,
            Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨g, eg, hg, bg⟩ := localStep op hv e
        obtain ⟨mc, f, ef, hf, bf⟩ := ih hg r
        refine ⟨(count_step e).trans mc, f, by simp [replay, eg, ef], hf, ?_⟩
        have b := budget_mono mc C 1
        simp only [Nat.mul_one] at b
        simp only [List.length_cons, Nat.mul_succ, Nat.add_mul]
        omega

-- Compatibility of zipper frames

private theorem assemble_plug (t : Tree) (fs : List Frame) : assemble t fs = plug t fs := by
  induction fs generalizing t with
  | nil => rfl
  | cons f fs ih => cases f <;> exact ih _

-- Joining successive preferred paths

private structure Slice where
  x : Nat
  a : Tree
  b : Tree
  frames : List Frame

private def Slice.tree (s : Slice) := assemble (.node s.x s.a s.b) s.frames

private def Slice.result (s : Slice) := bottomUpSplayAux s.x s.a s.b s.frames

private def Slice.halves (s : Slice) : Tree × Tree :=
  match s.result.1 with
  | .nil => (.nil, .nil)
  | .node _ a b => (a, b)

private theorem slice_root (s : Slice) : s.result.1 = .node s.x s.halves.1 s.halves.2 := by
  obtain ⟨a, b, e⟩ := aux_root s.x s.a s.b s.frames
  change s.result.1 = .node s.x a b at e
  simp [Slice.halves, e]

private theorem slice_contains (s : Slice) : s.x ∈ keys s.tree :=
  subset_assemble s.frames _ (by simp [keys])

private def tip : List Slice → Option Nat | [] => none | s :: _ => some s.x

private def space (ss : List Slice) := ss.flatMap (fun s => keys s.tree)

private def Material (h : Heap M) (w : Nat → M) : List Slice → Prop
  | [] => True
  | s :: ss => Image h w (tip ss) s.tree ∧ (keys s.tree).Nodup ∧ (keys s.tree).Disjoint (space ss)
      ∧ Material h w ss

private theorem space_cons (s : Slice) (ss : List Slice) : space (s :: ss) = keys s.tree ++
    space ss := rfl

private theorem material_frame {w} {h g : Heap M} (sz : g.cells.size = h.cells.size)
    {ss : List Slice}
    (old : Material h w ss) (off : ∀ j ∈ space ss, g.cell j = h.cell j) : Material g w ss := by
  induction ss with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨im, nd, dis, rest⟩ := old
    exact ⟨image_frame im sz (fun j hj => off j (List.mem_append_left _ hj)), nd, dis,
      ih rest (fun j hj => off j (List.mem_append_right _ hj))⟩

private theorem boundary_of_next {h : Heap M} {w t ss} (rest : Material h w ss)
    (dis : (keys t).Disjoint (space ss)) : Boundary h (tip ss) t := by
  cases ss with
  | nil => simp [Boundary, tip]
  | cons p ss =>
    intro j hj
    have eq : p.x = j := by simpa [tip] using hj
    subst j
    have kp := slice_contains p
    have sub : keys p.tree ⊆ space (p :: ss) := List.subset_append_left ..
    refine ⟨fun e => dis e (sub kp), ?_⟩
    have children := (image_mem rest.1 kp).2
    exact fun i hi => ⟨fun e => dis hi (sub (children i (.inl e))), fun e => dis hi (sub (children
        i (.inr e)))⟩

private def Slice.joined (s : Slice) (suffix : Tree) : Tree := .node s.x s.halves.1 suffix

private theorem nodup_joined {x : Nat} {a b : Tree} (xa : x ∉ keys a) (xb : x ∉ keys b)
    (na : (keys a).Nodup) (nb : (keys b).Nodup) (dis : (keys a).Disjoint (keys b)) :
    (keys (.node x a b)).Nodup := by
  rw [show keys (.node x a b) = keys a ++ x :: keys b by simp [keys], List.nodup_append]
  refine ⟨na, List.nodup_cons.mpr ⟨xb, nb⟩, ?_⟩
  intro i hi j hj eq
  subst j
  exact (List.mem_cons.mp hj).elim (fun e => xa (e ▸ hi)) (dis hi)

private structure Iterated (h g : Heap M) (w : Nat → M) (s : Slice) (ss : List Slice)
    (z : Tree) : Prop where
  joined : Image g w (tip ss) (s.joined z)
  nd : (keys (s.joined z)).Nodup
  tailDis : (keys (s.joined z)).Disjoint (space ss)
  tailMat : Material g w ss
  detached : Image g w (some s.x) s.halves.2
  detachDis : (keys s.halves.2).Disjoint (keys (s.joined z) ++ space ss)
  size : g.cells.size = h.cells.size
  work : g.work = h.work + s.result.2 + 2
  off : ∀ j ∉ keys s.tree, g.cell j = h.cell j
  cutKeys : keys (.node s.x s.halves.1 s.halves.2) = keys s.tree

private theorem iteration {h : Heap M} {w s ss z} (mat : Material h w (s :: ss))
    (suf : Image h w (some s.x) z) (ndz : (keys z).Nodup) (dz : (keys z).Disjoint (space (s ::
        ss))) :
    ∃ f, h.splay s.x = some f ∧ (f.cell s.x).up = tip ss ∧ Iterated h (f.splice s.x (root z)) w s
        ss z := by
  obtain ⟨sIm, ns, ds, rest⟩ := mat
  have live : Live h w (tip ss) s.tree := ⟨sIm, ns, boundary_of_next rest ds⟩
  obtain ⟨f, run, act⟩ := heap_splay live
  change Acts h f w (tip ss) s.tree s.result.1 (s.result.2 + 1) at act
  rw [slice_root] at act
  have rootUp := up_of_root act.live.im (rfl : root (.node s.x s.halves.1 s.halves.2) = _)
  refine ⟨f, run, rootUp, ?_⟩
  have kx := slice_contains s
  have inner (j : Nat) : j ∈ keys s.tree ↔ j = s.x ∨ j ∈ keys s.halves.1 ∨ j ∈ keys s.halves.2 :=
    act.sameKeys ▸ (join_mem (d := false))
  obtain ⟨xa, xb, na, _, dab⟩ := join_nodup (d := false) (x := s.x) (a := s.halves.1) (b :=
      s.halves.2) act.live.nd
  have zd : (keys z).Disjoint (keys s.tree) := fun _ hz hs => dz hz (List.mem_append_left _ hs)
  have zt : (keys z).Disjoint (space ss) := fun _ hz hs => dz hz (List.mem_append_right _ hs)
  have xz : s.x ∉ keys z := fun e => zd e kx
  have z' := image_frame suf act.size (fun j hj => act.off j (zd hj))
  obtain ⟨jn, det, other, sz, wk⟩ := splice_image act.live.im z' xa xb xz
  have off (j : Nat) (nj : j ∉ keys s.tree) := (other j (fun e => nj (e ▸ kx))).trans (act.off j nj)
  have memJ (j : Nat) : j ∈ keys (s.joined z) ↔ j = s.x ∨ j ∈ keys s.halves.1 ∨ j ∈ keys z :=
      join_mem (d := false)
  refine ⟨jn, nodup_joined xa xz na ndz (fun _ ha hz => zd hz ((inner _).mpr (.inr (.inl ha)))), ?_,
    material_frame (sz.trans act.size) rest (fun j hj => off j (fun e => ds e hj)), det, ?_,
    sz.trans act.size, by rw [wk, act.work]; omega, off, act.sameKeys⟩
  · intro j hj jt
    rcases (memJ j).mp hj with e | ha | hz
    · exact ds (e ▸ kx) jt
    · exact ds ((inner _).mpr (.inr (.inl ha))) jt
    · exact zt hz jt
  · intro j hb hj
    have js := (inner _).mpr (.inr (.inr hb))
    rcases List.mem_append.mp hj with hj | hj
    · rcases (memJ j).mp hj with e | ha | hz
      · exact xb (e ▸ hb)
      · exact dab ha hb
      · exact zd hz js
    · exact ds js hj

private def joinedAll (z : Tree) : List Slice → Tree
  | [] => z
  | s :: ss => joinedAll (s.joined z) ss

-- Payment for preferred-child changes

-- The intrinsic mass of a vertex counts itself and all components attached there by dashed edges.
-- Splaying preserves these masses; switching the right child changes only the pivot's mass.
private def virtual (m : Nat → Nat) (t : Tree) := ((keys t).map (fun i => (m i).log2)).sum

private def bank (m : Nat → Nat) (t : Tree) := 3 * pot m t + 3 * virtual m t

private theorem virt_node (m : Nat → Nat) (x : Nat) (a b : Tree) :
    virtual m (.node x a b) = virtual m a + (m x).log2 + virtual m b := by
  simp [virtual, keys, Nat.add_assoc]

private theorem local_agree {m n : Nat → Nat} {t : Tree} (onKeys : ∀ i ∈ keys t, m i = n i) :
    mass m t = mass n t ∧ pot m t = pot n t ∧ virtual m t = virtual n t := by
  induction t with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | node x a b iha ihb =>
    have mem := fun j => (join_mem (j := j) (d := false) (x := x) (a := a) (b := b)).mpr
    have h₁ := iha (fun j hj => onKeys j (mem _ (.inr (.inl hj))))
    have h₂ := ihb (fun j hj => onKeys j (mem _ (.inr (.inr hj))))
    simp only [mass, pot, virt_node, h₁.1, h₂.1, h₁.2.1, h₂.2.1, h₁.2.2, h₂.2.2,
        onKeys x (mem _ (.inl rfl)), and_self]

private def switchMass (m : Nat → Nat) (s : Slice) (z : Tree) : Nat → Nat :=
  Function.update m s.x (m s.x - mass m z + mass m s.halves.2)

-- `S` is the attached suffix mass, `N` the component mass, and `W`, `W'` the pivot's old and new
-- intrinsic masses. If the suffix and component have the same rank, `S + W' ≤ N` forces a rank
-- drop in the intrinsic mass. Otherwise the rank gap pays for a switch.
private theorem switch_rank {S W N W' : Nat} (hw : S < W) (hwn : W ≤ N) (hw' : 0 < W')
    (fit : S + W' ≤ N) : 3 + 3 * W'.log2 + 6 * S.log2 ≤
      3 * W.log2 + 6 * N.log2 + (if S = 0 then 3 else 0) := by
  have h₁ := monoRank hw.le
  have h₂ := monoRank hwn
  have h₃ := monoRank (show W' ≤ N by omega)
  split
  · rename_i hz; simp [hz] at *; omega
  · rename_i hn
    obtain small | small := splitRank (Nat.pos_of_ne_zero hn) hw' fit <;> omega

private theorem charge_iteration {h f : Heap M} {w s ss z} (i : Iterated h f w s ss z)
    (dz : s.x ∉ keys z) (nd : (keys s.tree).Nodup)
    (m : Nat → Nat) (hm : ∀ j, 0 < m j) (covers : mass m z < m s.x) :
    let m' := switchMass m s z
    (∀ j, 0 < m' j) ∧ mass m' (s.joined z) = mass m s.tree ∧
    s.result.2 + 2 + bank m' (s.joined z) + bank m' s.halves.2 + 14 * (mass m z).log2 ≤
      bank m s.tree + bank m z + 14 * (mass m s.tree).log2 + (if mass m z = 0 then 3 else 0) := by
  let m' := switchMass m s z
  have calcSplay := aux_access m hm s.x s.a s.b s.frames
  change mass m s.result.1 = mass m (plug (.node s.x s.a s.b) s.frames) ∧ _ at calcSplay
  rw [← assemble_plug] at calcSplay
  change mass m s.result.1 = mass m s.tree ∧ s.result.2 + 3 * pot m s.result.1 +
    8 * (mass m (.node s.x s.a s.b)).log2 ≤
    1 + 3 * pot m s.tree + 8 * (mass m s.tree).log2 at calcSplay
  rw [slice_root] at calcSplay
  obtain ⟨na, nb, _, _, _⟩ := join_nodup (d := false) (x := s.x) (a := s.halves.1) (b :=
      s.halves.2) (i.cutKeys ▸ nd)
  have agree (t : Tree) (absent : s.x ∉ keys t) :=
    local_agree (m := m') (n := m) (t := t) (fun j hj => Function.update_of_ne (show j ≠ s.x from
        fun e => absent (e ▸ hj)) ..)
  have A := agree _ na
  have B := agree _ nb
  have Z := agree z dz
  have atX : m' s.x = m s.x - mass m z + mass m s.halves.2 := by simp [m', switchMass]
  have hxPos : 0 < m' s.x := by omega
  have hm' (j : Nat) : 0 < m' j := by
    by_cases eq : j = s.x
    · exact eq ▸ hxPos
    · simpa [m', switchMass, eq] using hm j
  have massEq := calcSplay.1
  simp only [mass] at massEq
  have eqJ : mass m' (s.joined z) = mass m s.tree := by
    simp only [Slice.joined, mass, A.1, Z.1]; omega
  have pay := switch_rank covers (show m s.x ≤ mass m s.tree by omega) hxPos
    (show mass m z + m' s.x ≤ mass m s.tree by omega)
  have credit := calcSplay.2
  have low := monoRank (show mass m z ≤ mass m (.node s.x s.a s.b) by simp [mass]; omega)
  have vEq : virtual m (.node s.x s.halves.1 s.halves.2) = virtual m s.tree := by
    simp only [virtual, i.cutKeys]
  rw [virt_node] at vEq
  have potEq : pot m' (s.joined z) = (mass m s.tree).log2 + pot m s.halves.1 + pot m z := by
    change (mass m' (s.joined z)).log2 + _ + _ = _
    rw [eqJ, A.2.1, Z.2.1]
  simp only [pot, calcSplay.1] at credit
  refine ⟨hm', eqJ, ?_⟩
  change _ + bank m' (s.joined z) + bank m' _ + _ ≤ _
  simp only [bank, potEq, B.2.1, B.2.2]
  have newVirt : virtual m' (s.joined z) = virtual m s.halves.1 + (m' s.x).log2 + virtual m z := by
    simp only [Slice.joined, virt_node, A.2.2, Z.2.2]
  rw [newVirt]; omega

private def flow (m : Nat → Nat) (S : Nat) : List Slice → Prop
  | [] => True
  | s :: ss => S < m s.x ∧ flow m (mass m s.tree) ss

private def finalWeight (m : Nat → Nat) (z : Tree) : List Slice → Nat → Nat
  | [] => m
  | s :: ss => finalWeight (switchMass m s z) (s.joined z) ss

private theorem material_bounds {h : Heap M} {w ss} (mt : Material h w ss) :
    (space ss).Nodup ∧ space ss ⊆ List.range h.cells.size ∧ ss.length ≤ (space ss).length := by
  induction ss with
  | nil => simp [space]
  | cons s ss ih =>
    obtain ⟨im, nd, dis, rest⟩ := mt
    obtain ⟨nr, sub, len⟩ := ih rest
    rw [space_cons]
    refine ⟨List.nodup_append.mpr ⟨nd, nr, fun i hi j hj eq => dis hi (eq ▸ hj)⟩, ?_, ?_⟩
    · intro j hj
      exact (List.mem_append.mp hj).elim (fun e => List.mem_range.mpr (image_mem im e).1)
          (fun e => sub e)
    · have pos := List.length_pos_of_mem (slice_contains s)
      simp only [List.length_cons, List.length_append]; omega

-- The auxiliary-tree inventory

private structure Part where
  tree : Tree
  up : Option Nat

private def domain (A : List Part) := A.flatMap (fun c => keys c.tree)

private def lab (m : Nat → Nat) (A : List Part) (up : Option Nat) : Nat :=
  (A.map (fun c => if c.up = up then mass m c.tree else 0)).sum

-- The physical components partition the allocated handles. `lab m A (some x)` totals the
-- masses hanging from `x`; `lab m A none` totals the masses at the represented roots.
private structure Inventory (h : Heap M) (w : Nat → M) (A : List Part) (m : Nat → Nat) : Prop where
  im : ∀ c ∈ A, Image h w c.up c.tree
  nd : (domain A).Nodup
  complete : ∀ {x}, x ∈ domain A ↔ x < h.cells.size
  nonempty : ∀ c ∈ A, keys c.tree ≠ []
  parent : ∀ c ∈ A, ∀ i ∈ c.up, i < h.cells.size
  weights : ∀ x, m x = 1 + lab m A (some x)
  roots : lab m A none = h.cells.size

private theorem component_nd {h : Heap M} {w A m} (ok : Inventory h w A m) {c} (hc : c ∈ A) :
    (keys c.tree).Nodup := (List.nodup_flatMap.mp ok.nd).1 c hc

private theorem component_dis {h : Heap M} {w A m} (ok : Inventory h w A m) {a b}
    (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) : (keys a.tree).Disjoint (keys b.tree) := by
  let R (c d : Part) := (keys c.tree).Disjoint (keys d.tree)
  let symmR : Std.Symm R := ⟨fun _ _ r _ hc hd => r hd hc⟩
  have pair : A.Pairwise R := (List.nodup_flatMap.mp ok.nd).2
  exact pair.forall ha hb ne

private theorem pick_part {h : Heap M} {w A m} (ok : Inventory h w A m) {x : Nat}
    (hx : x < h.cells.size) :
    ∃ c ∈ A, x ∈ keys c.tree := List.mem_flatMap.mp (ok.complete.mpr hx)

private theorem node_mass_le {m : Nat → Nat} {t : Tree} {x : Nat} (mem : x ∈ keys t) : m x ≤
    mass m t := by
  induction t with
  | nil => simp [keys] at mem
  | node y a b iha ihb =>
    simp only [keys, BinarySearchTree.inorder_node, List.mem_append, List.mem_cons] at mem
    dsimp only [mass]
    rcases mem with ha | rfl | hb
    · have := iha ha; omega
    · omega
    · have := ihb hb; omega

private theorem lab_member {A : List Part} {m : Nat → Nat} {c : Part} (hc : c ∈ A) : mass m c.tree
    ≤ lab m A c.up := by
  unfold lab
  apply List.le_sum_of_mem
  apply List.mem_map.mpr ⟨c, hc, ?_⟩; simp

private theorem ascend {h : Heap M} {w A m c x} (ok : Inventory h w A m) (hc : c ∈ A) (e : c.up =
    some x) :
    mass m c.tree < m x := by
  have b := lab_member (m := m) hc
  rw [e] at b
  have wgt := ok.weights x; omega

private def ceilingMass (A : List Part) (m : Nat → Nat) := ((A.map (fun c => mass m c.tree)).sum)

private theorem ceiling_member {A : List Part} {m : Nat → Nat} {c : Part} (hc : c ∈ A) :
    mass m c.tree ≤ ceilingMass A m := by
  unfold ceilingMass
  apply List.le_sum_of_mem
  exact List.mem_map.mpr ⟨_, hc, rfl⟩

private theorem cap_part {h : Heap M} {w A m} (ok : Inventory h w A m) (c : Part) (hc : c ∈ A) :
    mass m c.tree ≤ h.cells.size := by
  cases he : c.up with
  | none => have h := lab_member (m := m) hc; rw [he, ok.roots] at h; exact h
  | some x =>
    obtain ⟨p, hp, xp⟩ := pick_part ok (ok.parent c hc x (he ▸ rfl))
    have lt := (ascend ok hc he).trans_le (node_mass_le xp)
    exact lt.le.trans (cap_part ok p hp)
termination_by ceilingMass A m - mass m c.tree
decreasing_by have := ceiling_member (m := m) hp; omega

private def listed (s : Slice) (ss : List Slice) := Part.mk s.tree (tip ss)

private def itinerary : List Slice → List Part
  | [] => []
  | s :: ss => listed s ss :: itinerary ss

private theorem itinerary_domain (ss : List Slice) : domain (itinerary ss) = space ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => change keys s.tree ++ domain (itinerary ss) = keys s.tree ++ space ss; rw [ih]

private theorem itinerary_mem {ss : List Slice} {x : Nat} (hx : x ∈ space ss) :
    ∃ c ∈ itinerary ss, x ∈ keys c.tree := by
  rw [← itinerary_domain ss] at hx
  exact List.mem_flatMap.mp hx

private structure RouteIn (A : List Part) (m : Nat → Nat) (s : Slice) (ss : List Slice) : Prop where
  included : itinerary (s :: ss) ⊆ A
  ordered : ∀ c ∈ itinerary ss, mass m s.tree < mass m c.tree
  increasing : flow m 0 (s :: ss)
  unique : (itinerary (s :: ss)).Nodup

private theorem route_from {h : Heap M} {w A m} (ok : Inventory h w A m) {x} (c : Part)
    (hc : c ∈ A) (hx : x ∈ keys c.tree) :
    ∃ s ss, s.x = x ∧ listed s ss = c ∧ RouteIn A m s ss := by
  obtain ⟨a, b, fs, treeEq⟩ := focus_exists c.tree x hx
  let s := Slice.mk x a b fs
  have t : s.tree = c.tree := treeEq
  have pos : 0 < m x := by rw [ok.weights]; omega
  cases he : c.up with
  | none =>
    have pc : listed s [] = c := by cases c; simp_all [listed, tip]
    refine ⟨s, [], rfl, pc, ?_, ?_, ?_, ?_⟩
    · simpa [itinerary, pc] using hc
    · simp [itinerary]
    · exact ⟨pos, trivial⟩
    · simp [itinerary]
  | some y =>
    obtain ⟨p, hp, hyp⟩ := pick_part ok (ok.parent c hc y (he ▸ rfl))
    have cover := ascend ok hc he
    have lt := cover.trans_le (node_mass_le hyp)
    obtain ⟨q, qs, qx, qc, rec⟩ := route_from ok p hp hyp
    have pc : listed s (q :: qs) = c := by cases c; simp_all [listed, tip]
    have qt : q.tree = p.tree := congrArg Part.tree qc
    have allLt (j : Part) (hj : j ∈ itinerary (q :: qs)) : mass m c.tree < mass m j.tree := by
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa only [qc] using lt
      · exact lt.trans (qt ▸ rec.ordered _ hj)
    refine ⟨s, q :: qs, rfl, pc, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact pc ▸ hc
      · exact rec.included hj
    · simpa only [t] using allLt
    · exact ⟨pos, by rw [t, qx]; exact cover, rec.increasing.2⟩
    · rw [itinerary, List.nodup_cons, pc]
      exact ⟨fun mem => (Nat.lt_irrefl _ (allLt c mem)), rec.unique⟩
termination_by ceilingMass A m - mass m c.tree
decreasing_by have := ceiling_member (m := m) hp; omega

private theorem itinerary_material {h : Heap M} {w A m ss} (ok : Inventory h w A m)
    (inc : itinerary ss ⊆ A) (nd : (itinerary ss).Nodup) : Material h w ss := by
  induction ss with
  | nil => trivial
  | cons s ss ih =>
    have hc := inc (List.mem_cons_self (a := listed s ss) (l := itinerary ss))
    have sub : itinerary ss ⊆ A := fun _ he => inc (List.mem_cons_of_mem _ he)
    obtain ⟨absent, nod⟩ := List.nodup_cons.mp nd
    refine ⟨ok.im _ hc, component_nd ok hc, ?_, ih sub nod⟩
    intro x hx other
    obtain ⟨c, he, xc⟩ := itinerary_mem other
    exact component_dis ok hc (sub he) (fun eq => absent (eq ▸ he)) hx xc

-- Transporting the inventory through expose

private def box (t : Tree) (u : Option Nat) : List Part :=
  match t with
  | .nil => []
  | .node _ _ _ => [⟨t, u⟩]

private def balance (m : Nat → Nat) (A : List Part) := (A.map (fun c => bank m c.tree)).sum

private theorem box_domain (t : Tree) (u : Option Nat) : domain (box t u) = keys t := by
  cases t <;> simp [domain, box, keys]

private theorem box_lab (m : Nat → Nat) (t : Tree) (u v : Option Nat) :
    lab m (box t u) v = if u = v then mass m t else 0 := by
  cases t <;> simp [lab, box, mass]

private theorem box_balance (m : Nat → Nat) (t : Tree) (u : Option Nat) :
    balance m (box t u) = bank m t := by cases t <;> simp [box, balance, bank, pot, virtual, keys]

private theorem box_mem {t : Tree} {u : Option Nat} {c : Part} (hc : c ∈ box t u) :
    c = ⟨t, u⟩ ∧ keys t ≠ [] := by cases t <;> simp_all [box, keys]

private theorem dom_append (A B : List Part) : domain (A ++ B) = domain A ++ domain B := by
  simp [domain]

private theorem lab_append (m : Nat → Nat) (a b : List Part) (u : Option Nat) :
    lab m (a ++ b) u = lab m a u + lab m b u := by simp [lab]

private theorem lab_cons (m : Nat → Nat) (c : Part) (a : List Part) (u : Option Nat) :
    lab m (c :: a) u = (if c.up = u then mass m c.tree else 0) + lab m a u := rfl

private theorem lab_perm {m : Nat → Nat} {A B : List Part} (p : A.Perm B) (u : Option Nat) :
    lab m A u = lab m B u := (p.map _).sum_eq

private theorem dom_perm {A B : List Part} (p : A.Perm B) : (domain A).Perm (domain B) :=
  p.flatMap (fun _ _ => List.Perm.refl _)

private theorem inv_perm {h : Heap M} {w m A B} (ok : Inventory h w A m) (p : A.Perm B) :
    Inventory h w B m where
  im c hc := ok.im c (p.mem_iff.mpr hc)
  nd := (dom_perm p).nodup_iff.mp ok.nd
  complete := (dom_perm p).mem_iff.symm.trans ok.complete
  nonempty c hc := ok.nonempty c (p.mem_iff.mpr hc)
  parent c hc := ok.parent c (p.mem_iff.mpr hc)
  weights j := (ok.weights j).trans (congrArg (1 + ·) (lab_perm p _))
  roots := (lab_perm p _).symm.trans ok.roots

private theorem raw_inv {h g : Heap M} {w w' m m' A B} (ok : Inventory h w A m)
    (dom : (domain A).Perm (domain B)) (size : g.cells.size = h.cells.size)
    (im : ∀ c ∈ B, Image g w' c.up c.tree) (ne : ∀ c ∈ B, keys c.tree ≠ [])
    (pp : ∀ c ∈ B, ∀ j ∈ c.up, j < g.cells.size)
    (v : ∀ j, m' j = 1 + lab m' B (some j)) (rootMass : lab m' B none = lab m A none) : Inventory
        g w' B m' :=
  ⟨im, dom.nodup_iff.mp ok.nd, fun {_} => size ▸ dom.mem_iff.symm.trans ok.complete, ne, pp, v,
    size ▸ rootMass.trans ok.roots⟩

private theorem inv_iter {h g : Heap M} {w s ss z m R} (i : Iterated h g w s ss z)
    (ok : Inventory h w (listed s ss :: box z (some s.x) ++ R) m) :
    Inventory g w (⟨s.joined z, tip ss⟩ :: box s.halves.2 (some s.x) ++ R) (switchMass m s z) := by
  let P := listed s ss
  let Q : Part := ⟨s.joined z, tip ss⟩
  let rz := box z (some s.x)
  let rb := box s.halves.2 (some s.x)
  let A := P :: rz ++ R
  let B := Q :: rb ++ R
  let n := switchMass m s z
  have old : Inventory h w A m := ok
  have oldDom : domain A = keys s.tree ++ (keys z ++ domain R) := by
    change keys s.tree ++ domain (box z (some s.x) ++ R) = _; rw [dom_append, box_domain]
  have newDom : domain B = keys (s.joined z) ++ (keys s.halves.2 ++ domain R) := by
    change keys (s.joined z) ++ domain (box s.halves.2 (some s.x) ++ R) = _; rw [dom_append,
        box_domain]
  have perm : (domain A).Perm (domain B) := by
    rw [oldDom, newDom, ← i.cutKeys]
    simp only [Slice.joined, keys, BinarySearchTree.inorder_node, List.append_assoc,
        List.cons_append]
    apply List.Perm.append_left
    apply List.Perm.cons
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := keys s.halves.2) (l₂ :=
        keys z)).append_right (domain R)
  have nd := old.nd; rw [oldDom] at nd
  obtain ⟨ns, _, cross⟩ := List.nodup_append.mp nd
  have xin := slice_contains s
  have xz : s.x ∉ keys z := fun e => cross _ xin _ (List.mem_append_left _ e) rfl
  have outside {j} (hj : j ∈ domain R) : j ∉ keys s.tree := fun jt =>
      cross _ jt _ (List.mem_append_right _ hj) rfl
  have hm (j : Nat) : 0 < m j := by rw [ok.weights]; omega
  have before (u : Option Nat) : lab m A u = (if tip ss = u then mass m s.tree else 0) +
      ((if some s.x = u then mass m z else 0) + lab m R u) := by
    change lab m (P :: (box z (some s.x) ++ R)) u = _
    rw [lab_cons, lab_append, box_lab]; rfl
  have cover : mass m z < m s.x := by
    have e := old.weights s.x; rw [before] at e; simp only [ite_true] at e; omega
  obtain ⟨_, eqM, _⟩ := charge_iteration i xz ns m hm cover
  have agree {t : Tree} (xt : s.x ∉ keys t) := local_agree (t := t) (m := n) (n := m)
    (fun j hj => Function.update_of_ne (show j ≠ s.x from fun e => xt (e ▸ hj)) ..)
  have nr : s.x ∉ keys s.halves.2 := by
    have ⟨_, notR, _, _, _⟩ := join_nodup (d := false) (x := s.x) (a := s.halves.1) (b :=
        s.halves.2) (i.cutKeys ▸ ns)
    exact notR
  have rMass (c : Part) (hc : c ∈ R) := (agree (t := c.tree) (fun hx =>
      outside (List.mem_flatMap.mpr ⟨c, hc, hx⟩) xin)).1
  have labR (u : Option Nat) : lab n R u = lab m R u := by
    unfold lab
    rw [List.map_congr_left (fun c hc => congrArg (fun v => if c.up = u then v else 0) (rMass c
        hc))]
  have afterL (u : Option Nat) : lab n B u = (if tip ss = u then mass m s.tree else 0) +
      ((if some s.x = u then mass m s.halves.2 else 0) + lab m R u) := by
    change mass n (s.joined z) = _ at eqM
    change lab n (Q :: (box s.halves.2 (some s.x) ++ R)) u = _
    rw [lab_cons, lab_append, box_lab, labR, (agree nr).1]
    change (if tip ss = u then mass n (s.joined z) else 0) + _ = _
    rw [eqM]
  have inR {c : Part} (hc : c ∈ R) : c ∈ A := List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  have inP : P ∈ A := List.mem_cons_self
  refine raw_inv old perm i.size ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact i.joined
    · rcases List.mem_append.mp hc with cb | cr
      · obtain ⟨rfl, _⟩ := box_mem cb; exact i.detached
      · exact image_frame (old.im c (inR cr)) i.size fun j hj =>
          i.off j (outside (List.mem_flatMap.mpr ⟨c, cr, hj⟩))
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [Slice.joined, keys]
    · rcases List.mem_append.mp hc with cb | cr
      · obtain ⟨rfl, ne⟩ := box_mem cb; exact ne
      · exact old.nonempty c (inR cr)
  · intro c hc j hj
    rw [i.size]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact old.parent P inP j hj
    · rcases List.mem_append.mp hc with cb | cr
      · obtain ⟨rfl, _⟩ := box_mem cb
        obtain rfl : s.x = j := by simpa using hj
        exact (image_mem (old.im P inP) xin).1
      · exact old.parent c (inR cr) j hj
  · intro j
    rw [afterL]; have oj := old.weights j; rw [before] at oj
    by_cases eq : j = s.x
    · subst j; simp [switchMass] at oj ⊢; omega
    · simpa [n, switchMass, eq, Ne.symm eq] using oj
  · rw [afterL, before]; simp

private theorem balance_cons (m : Nat → Nat) (c : Part) (R : List Part) :
    balance m (c :: R) = bank m c.tree + balance m R := rfl

private theorem balance_append (m : Nat → Nat) (A B : List Part) :
    balance m (A ++ B) = balance m A + balance m B := by simp [balance]

private theorem balance_perm {m : Nat → Nat} {A B : List Part} (eq : A.Perm B) :
    balance m A = balance m B := (eq.map _).sum_eq

private theorem charge_stock {h g : Heap M} {w s ss z m R} (i : Iterated h g w s ss z)
    (ok : Inventory h w (listed s ss :: (box z (some s.x) ++ R)) m) :
    let n := switchMass m s z
    g.work + balance n (⟨s.joined z, tip ss⟩ :: (box s.halves.2 (some s.x) ++ R)) +
        14 * (mass m z).log2 ≤
    h.work + balance m (listed s ss :: (box z (some s.x) ++ R)) + 14 * (mass m s.tree).log2 +
      (if mass m z = 0 then 3 else 0) := by
  let n := switchMass m s z
  have nod := ok.nd
  change (keys s.tree ++ domain (box z (some s.x) ++ R)).Nodup at nod
  rw [dom_append, box_domain] at nod
  obtain ⟨ns, _, cross⟩ := List.nodup_append.mp nod
  have atx := ok.weights s.x
  rw [lab_cons, lab_append, box_lab] at atx
  simp only [ite_true] at atx
  have hm (j : Nat) : 0 < m j := by rw [ok.weights]; omega
  have ⟨_, _, bound⟩ := charge_iteration i (fun e => cross _ (slice_contains s) _
      (List.mem_append_left _ e) rfl) ns m hm (by omega)
  have res : balance n R = balance m R := by
    apply congrArg List.sum (List.map_congr_left ?_)
    intro c hc
    have ⟨_, po, vi⟩ := local_agree (t := c.tree) (m := n) (n := m) (fun j hj =>
        Function.update_of_ne
      (show j ≠ s.x from fun eq => cross _ (slice_contains s) _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c, hc, eq ▸ hj⟩)) rfl) ..)
    simp only [bank, po, vi]
  dsimp only
  simp only [balance_cons, balance_append, box_balance, i.work, listed]
  change _ + (bank n (s.joined z) + (bank n s.halves.2 + balance n R)) + _ ≤ _
  rw [res]
  change s.result.2 + 2 + bank n (s.joined z) + bank n s.halves.2 + _ ≤ _ at bound
  omega

private theorem inv_reshape {h g : Heap M} {w u t t' k m R} (a : Acts h g w u t t' k)
    (ok : Inventory h w (⟨t, u⟩ :: R) m) (ma : mass m t' = mass m t) : Inventory g w (⟨t',
        u⟩ :: R) m := by
  have labEq (v : Option Nat) : lab m (⟨t', u⟩ :: R) v = lab m (⟨t, u⟩ :: R) v :=
      by simp only [lab_cons, ma]
  obtain ⟨_, _, cross⟩ := List.nodup_append.mp ok.nd
  have whole : (domain (⟨t, u⟩ :: R)).Perm (domain (⟨t', u⟩ :: R)) := by
    change (keys t ++ domain R).Perm (keys t' ++ domain R); rw [a.sameKeys]
  refine raw_inv ok whole a.size ?_ ?_ ?_ (fun j => (labEq (some j)) ▸ ok.weights j) (labEq none)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact a.live.im
    · refine image_frame (ok.im _ (List.mem_cons_of_mem _ hc)) a.size fun j hj => a.off j ?_
      exact fun e => cross _ e _ (List.mem_flatMap.mpr ⟨c, hc, hj⟩) rfl
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact a.sameKeys ▸ ok.nonempty _ List.mem_cons_self
    · exact ok.nonempty _ (List.mem_cons_of_mem _ hc)
  · intro c hc j hj
    rw [a.size]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ok.parent _ List.mem_cons_self j hj
    · exact ok.parent _ (List.mem_cons_of_mem _ hc) j hj

private theorem remove_route {ss : List Slice} {A : List Part} (inc : itinerary ss ⊆ A) (nd :
    (itinerary ss).Nodup) :
    ∃ R, A.Perm (itinerary ss ++ R) := by
  obtain ⟨l, eq, sub⟩ := List.subperm_of_subset nd inc
  obtain ⟨R, p⟩ := sub.exists_perm_append
  exact ⟨R, p.trans (eq.append_right _)⟩

private def scraps (R : List Part) : List Slice → List Part
  | [] => R
  | s :: ss => scraps (box s.halves.2 (some s.x) ++ R) ss

private theorem interchange {α : Type} (a b r : List α) : (a ++ (b ++ r)).Perm (b ++ (a ++ r)) := by
  simpa [List.append_assoc] using (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right r

private theorem final_access {h g : Heap M} {w u x a b fs t m R} (act : Acts h g w u t
    (bottomUpSplayAux x a b fs).1
    ((bottomUpSplayAux x a b fs).2 + 1)) (ok : Inventory h w (⟨t, u⟩ :: R) m) (eq : assemble
        (.node x a b) fs = t) :
    Inventory g w (⟨(bottomUpSplayAux x a b fs).1, u⟩ :: R) m ∧
    g.work + balance m (⟨(bottomUpSplayAux x a b fs).1, u⟩ :: R) ≤ h.work + balance m (⟨t,
        u⟩ :: R) +
      2 + 8 * (mass m t).log2 := by
  have hm (j : Nat) : 0 < m j := by rw [ok.weights]; omega
  obtain ⟨massEq, bound⟩ := aux_access m hm x a b fs
  rw [← assemble_plug, eq] at massEq bound
  refine ⟨inv_reshape act ok massEq, ?_⟩
  have virtEq : virtual m (bottomUpSplayAux x a b fs).1 = virtual m t := by simp only [virtual,
      act.sameKeys]
  simp only [balance_cons, bank, virtEq, act.work]; omega

private theorem global_loop {h : Heap M} {w target z s ss fuel m R}
    (ok : Inventory h w (itinerary (s :: ss) ++ (box z (some s.x) ++ R)) m)
    (mt : Material h w (s :: ss)) (suf : Image h w (some s.x) z) (nz : (keys z).Nodup)
    (dz : (keys z).Disjoint (space (s :: ss))) (targetIn : target ∈ keys z ∨ target =
        s.x) (enough : ss.length < fuel) :
    ∃ g t, Heap.exposeLoop target fuel h s.x (root z) = some g ∧
      Inventory g w (⟨t, none⟩ :: scraps R (s :: ss)) (finalWeight m z (s :: ss)) ∧
      root t = some target ∧ keys t = keys (joinedAll z (s :: ss)) ∧
      g.work + balance (finalWeight m z (s :: ss)) (⟨t, none⟩ :: scraps R (s :: ss)) +
          14 * (mass m z).log2 ≤
        h.work + balance m (itinerary (s :: ss) ++ (box z (some s.x) ++ R)) + 2 +
            22 * h.cells.size.log2 +
        (if mass m z = 0 then 3 else 0) := by
  induction fuel generalizing h s ss z m R with
  | zero => omega
  | succ fuel ih =>
    let tail := itinerary ss ++ R
    let P := listed s ss
    let J := s.joined z
    let b := box s.halves.2 (some s.x)
    let A := itinerary (s :: ss) ++ (box z (some s.x) ++ R)
    let N := P :: (box z (some s.x) ++ tail)
    let Q : Part := ⟨J, tip ss⟩
    let B := Q :: (b ++ tail)
    let n := switchMass m s z
    have perm : A.Perm N := List.Perm.cons P (interchange (itinerary ss) (box z (some s.x)) R)
    have inv := inv_perm ok perm
    obtain ⟨f, run, up, i⟩ := iteration mt suf nz dz
    let k := f.splice s.x (root z)
    have next : Inventory k w B n := inv_iter i inv
    have charge := charge_stock i inv
    change k.work + balance n B + 14 * (mass m z).log2 ≤ h.work + balance m N +
        14 * (mass m s.tree).log2 + _ at charge
    rw [← balance_perm perm] at charge
    have mpos (j : Nat) : 0 < m j := by rw [ok.weights]; omega
    have covers : mass m z < m s.x := by
      have e := inv.weights s.x
      change m s.x = 1 + lab m (P :: (box z (some s.x) ++ tail)) (some s.x) at e
      rw [lab_cons, lab_append, box_lab] at e; simp only [ite_true] at e; omega
    have ⟨np, eqJ, _⟩ := charge_iteration i (fun e => dz e (List.mem_append_left _ (slice_contains
        s))) mt.2.1 m mpos covers
    change mass n J = mass m s.tree at eqJ
    have targetJ : target ∈ keys J := (join_mem (d := false)).mpr (targetIn.elim (fun e =>
        .inr (.inr e)) Or.inl)
    cases ss with
    | nil =>
      obtain ⟨a, c, fs, eq⟩ := focus_exists J target targetJ
      have live : Live k w none (assemble (.node target a c) fs) := eq ▸
        (show Live k w none J from ⟨i.joined, i.nd, by simp [Boundary]⟩)
      obtain ⟨g, run', act⟩ := heap_splay live
      rw [eq] at act
      obtain ⟨out, cost⟩ := final_access (R := b ++ R) act next eq
      obtain ⟨a', c', er⟩ := aux_root target a c fs
      refine ⟨g, _, by simpa [Heap.exposeLoop, run, up, tip] using run', out, er ▸ rfl,
          act.sameKeys, ?_⟩
      have cap := monoRank (cap_part next Q List.mem_cons_self)
      change (mass n J).log2 ≤ k.cells.size.log2 at cap
      change g.work + balance n (⟨(bottomUpSplayAux target a c fs).1, none⟩ :: (b ++ R)) + _ ≤
        h.work + balance m A + 2 + 22 * h.cells.size.log2 + _
      change g.work + _ ≤ k.work + balance n B + 2 + 8 * (mass n J).log2 at cost
      rw [show k.cells.size = h.cells.size from i.size] at cap
      rw [← eqJ] at charge
      omega
    | cons p ps =>
      let D := itinerary (p :: ps) ++ (box J (some p.x) ++ (b ++ R))
      have reord : B.Perm D := by
        change (Q :: (b ++ (itinerary (p :: ps) ++ R))).Perm (itinerary (p :: ps) ++ (Q :: (b ++
            R)))
        simpa [List.append_assoc] using interchange (Q :: b) (itinerary (p :: ps)) R
      have ok' : Inventory k w D n := inv_perm next reord
      obtain ⟨g, t, run', out, rt, ord, cost⟩ := ih (R := b ++ R) ok' i.tailMat i.joined i.nd
          i.tailDis
        (.inl targetJ) (by simp only [List.length_cons] at enough; omega)
      refine ⟨g, t, ?_, out, rt, ord, ?_⟩
      · simpa [Heap.exposeLoop, run, up, tip, J, k, Slice.joined, root, SplayTree.root?] using run'
      · change g.work + _ + 14 * (mass n J).log2 ≤ k.work + balance n D + 2 +
          22 * k.cells.size.log2 +
          (if mass n J = 0 then 3 else 0) at cost
        have pos : mass n J ≠ 0 := by
          have p₀ : 0 < n s.x := np s.x
          change n s.x + mass n s.halves.1 + mass n z ≠ 0; omega
        rw [← balance_perm reord, show k.cells.size = h.cells.size from i.size] at cost
        simp only [pos, ite_false, Nat.add_zero] at cost
        rw [← eqJ] at charge
        change g.work + balance (finalWeight n J (p :: ps)) (⟨t, none⟩ :: scraps (b ++
            R) (p :: ps)) + _ ≤
          h.work + balance m A + 2 + 22 * h.cells.size.log2 + _
        omega

private theorem joined_last' {x : Nat} {z : Tree} (ss : List Slice) (last : (keys z).getLast? =
    some x) :
    (keys (joinedAll z ss)).getLast? = some x := by
  induction ss generalizing z with
  | nil => exact last
  | cons s ss ih =>
    apply ih (z := s.joined z)
    obtain ⟨pref, eq⟩ := List.getLast?_eq_some_iff.mp last
    apply List.getLast?_eq_some_iff.mpr
    refine ⟨keys s.halves.1 ++ s.x :: pref, ?_⟩
    simp only [Slice.joined, keys, BinarySearchTree.inorder_node] at *
    rw [eq]; simp [List.append_assoc]

private theorem last_nil_right {x : Nat} {t : Tree} (nd : (keys t).Nodup)
    (rootEq : root t = some x) (last : (keys t).getLast? = some x) : ∃ a, t = .node x a .nil := by
  cases t with
  | nil => cases rootEq
  | node k a b =>
    obtain rfl : k = x := Option.some.inj rootEq
    by_cases hb : keys b = []
    · cases b with
      | nil => exact ⟨_, rfl⟩
      | node y c d => simp [keys] at hb
    · have ne := (join_nodup (d := false) (x := k) (a := a) (b := b) nd).2.1
      have e : keys (.node k a b) = (keys a ++ [k]) ++ keys b := by simp [keys]
      rw [e, List.getLast?_append_of_ne_nil _ hb] at last
      exact False.elim (ne (List.mem_of_getLast? last))

private theorem full_expose {h : Heap M} {w m A} (ok : Inventory h w A m) (x : Nat)
    (hx : x < h.cells.size) :
    ∃ s ss R g a, s.x = x ∧ A.Perm (itinerary (s :: ss) ++ R) ∧ h.expose x = some g ∧
      keys (.node x a .nil) = keys (joinedAll .nil (s :: ss)) ∧
      Inventory g w (⟨.node x a .nil, none⟩ :: scraps R (s :: ss)) (finalWeight m .nil (s :: ss)) ∧
      g.work + balance (finalWeight m .nil (s :: ss)) (⟨.node x a .nil, none⟩ :: scraps R (s ::
          ss)) ≤
        h.work + balance m A + 5 + 22 * h.cells.size.log2 := by
  obtain ⟨c, hc, mem⟩ := pick_part ok hx
  obtain ⟨s, ss, rfl, _, route⟩ := route_from ok c hc mem
  have mt := itinerary_material ok route.included route.unique
  obtain ⟨R, perm⟩ := remove_route route.included route.unique
  have inv := inv_perm ok perm
  obtain ⟨nd, sub, len⟩ := material_bounds mt
  have n := (List.subperm_of_subset nd sub).length_le
  simp only [List.length_cons] at len
  simp only [List.length_range] at n
  obtain ⟨g, t, run, post, rootEq, ord, bound⟩ := global_loop (z := .nil) (R := R) (fuel :=
      h.cells.size + 1)
    inv mt (by trivial) (by simp [keys]) (by simp [keys]) (.inr rfl) (by omega)
  have last : (keys (joinedAll .nil (s :: ss))).getLast? = some s.x :=
    joined_last' (z := s.joined .nil) ss (by simp [Slice.joined, keys])
  obtain ⟨a, rfl⟩ := last_nil_right (component_nd post (List.mem_cons_self (a :=
      Part.mk t none))) rootEq (ord ▸ last)
  refine ⟨s, ss, R, g, a, rfl, perm, run, ord, post, ?_⟩
  change _ + _ + 14 * (0:Nat).log2 ≤ h.work + balance m (itinerary (s :: ss) ++ R) + 2 + 22 * _ +
      3 at bound
  rw [← balance_perm perm] at bound
  have zero : (0 : Nat).log2 = 0 := rfl
  rw [zero] at bound; omega

-- Reading preferred paths from a reference forest

private abbrev Paths := List (List Nat)

private def EdgeIn (P : Paths) (x y : Nat) := ∃ p ∈ P, (x, y) ∈ pathEdges p

private theorem edge_split {p : List Nat} {x y : Nat} :
    (x, y) ∈ pathEdges p ↔ ∃ a b, p = a ++ x :: y :: b := by
  induction p with
  | nil => simp [pathEdges]
  | cons k l ih =>
    cases l with
    | nil =>
      constructor
      · simp [pathEdges]
      · rintro ⟨a, b, e⟩; cases a <;> simp at e
    | cons h r =>
      change (x, y) ∈ (k, h) :: pathEdges (h :: r) ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (e | ⟨a, b, eq⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨[], r, rfl⟩
        · exact ⟨k :: a, b, congrArg (k :: ·) eq⟩
      · rintro ⟨a, b, e⟩
        cases a with
        | nil => simp only [List.nil_append, List.cons.injEq] at e; exact Or.inl (Prod.ext
            e.1.symm e.2.1.symm)
        | cons j a => exact Or.inr ⟨a, b, (List.cons.inj e).2⟩

private theorem occurrence_unique {P : Paths} {a b c d : List Nat} {x : Nat} (nd : P.flatten.Nodup)
    (p : a ++ x :: b ∈ P) (q : c ++ x :: d ∈ P) : a = c ∧ b = d := by
  obtain ⟨unique, dis⟩ := List.nodup_flatten.mp nd
  let symmDis : Std.Symm (List.Disjoint (α := Nat)) := ⟨fun _ _ h _ ha hb => h hb ha⟩
  have eq : a ++ x :: b = c ++ x :: d := by
    by_contra ne
    exact dis.forall p q ne (by simp : x ∈ a ++ x :: b) (by simp)
  have n := unique _ p
  obtain ⟨_, nr, sep⟩ := List.nodup_append.mp n
  have nx := (List.nodup_cons.mp nr).1
  have na : x ∉ a := fun e => sep _ e _ List.mem_cons_self rfl
  have ⟨e, _, f⟩ := (List.append_cons_inj_of_notMem na nx).mp eq
  exact ⟨e, f⟩

private theorem occurs_edge {P : Paths} {x y : Nat} :
    EdgeIn P x y ↔ ∃ a b, a ++ x :: y :: b ∈ P := by
  constructor
  · rintro ⟨p, hp, e⟩; obtain ⟨a, b, rfl⟩ := edge_split.mp e; exact ⟨a, b, hp⟩
  · rintro ⟨a, b, hp⟩; exact ⟨_, hp, edge_split.mpr ⟨a, b, rfl⟩⟩

private theorem next_tails {P Q : Paths} (nd : P.flatten.Nodup) (nd' : Q.flatten.Nodup)
    (edges : ∀ x y, EdgeIn P x y ↔ EdgeIn Q x y) (a b c d : List Nat) (x : Nat)
    (p : a ++ x :: b ∈ P) (q : c ++ x :: d ∈ Q) : b = d := by
  induction b generalizing a c d x with
  | nil =>
    cases d with
    | nil => rfl
    | cons y d =>
      obtain ⟨u, v, pp⟩ := occurs_edge.mp ((edges x y).mpr (occurs_edge.mpr ⟨c, d, q⟩))
      have eq := (occurrence_unique nd p pp).2
      cases eq
  | cons y b ih =>
    obtain ⟨u, v, qq⟩ := occurs_edge.mp ((edges x y).mp (occurs_edge.mpr ⟨a, b, p⟩))
    have eq := (occurrence_unique nd' q qq).2
    subst d
    exact congrArg (y :: ·) (ih (a ++ [x]) (c ++ [x]) v y (by simpa using p) (by simpa using q))

private theorem same_components {P Q : Paths} (nd : P.flatten.Nodup) (nd' : Q.flatten.Nodup)
    (edges : ∀ x y, EdgeIn P x y ↔ EdgeIn Q x y) (verts : ∀ x ∈ P.flatten, x ∈ Q.flatten)
    {p : List Nat} (hp : p ∈ P) (ne : p ≠ []) : p ∈ Q := by
  obtain ⟨x, b, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨q, hq, hx⟩ := List.mem_flatten.mp (verts x (List.mem_flatten.mpr ⟨_, hp,
      List.mem_cons_self⟩))
  obtain ⟨c, d, rfl⟩ := List.append_of_mem hx
  have tails := next_tails nd nd' edges [] b c d x hp hq
  subst d
  rcases List.eq_nil_or_concat c with rfl | ⟨u, y, rfl⟩
  · exact hq
  · have edge : EdgeIn Q y x := occurs_edge.mpr ⟨u, b, by simpa [List.concat_eq_append] using hq⟩
    obtain ⟨i, j, pp⟩ := occurs_edge.mp ((edges y x).mpr edge)
    have eq := (occurrence_unique (a := []) (c := i ++ [y]) nd hp (by simpa using pp)).1
    simp at eq

private def Functional (E : List (Nat × Nat)) := ∀ a b c, (a, b) ∈ E → (a, c) ∈ E → b = c

private theorem edges_cons {r x y : Nat} {p : List Nat} : (x, y) ∈ pathEdges (r :: p) ↔
    (x = r ∧ p.head? = some y) ∨ (x, y) ∈ pathEdges p := by
  cases p with
  | nil => simp [pathEdges]
  | cons a b => change (x, y) ∈ (r, a) :: pathEdges (a :: b) ↔ _; simp [eq_comm]

private theorem edge_prepend {r : Nat} {p : List Nat} {qs : Paths} {x y : Nat} :
    EdgeIn ((r :: p) :: qs) x y ↔ (x = r ∧ p.head? = some y) ∨ EdgeIn (p :: qs) x y := by
  simp [EdgeIn, edges_cons, or_assoc]

private theorem list_internal (E : List (Nat × Nat)) (r : Nat) (cs : List RT) (x y : Nat) :
    let z := decomp.decompList E r cs
    EdgeIn (z.1 :: z.2) x y ↔ ∃ c ∈ cs, EdgeIn (treePaths E c) x y := by
  induction cs with
  | nil => simp [decomp.decompList, EdgeIn, pathEdges]
  | cons c cs ih =>
    dsimp only at ih ⊢
    rw [decomp.decompList]
    rcases e : decomp E c with ⟨d, dr⟩
    rcases f : decomp.decompList E r cs with ⟨p, pr⟩
    rw [f] at ih
    simp only [EdgeIn, List.mem_cons, exists_eq_or_imp] at ih
    by_cases pick : (r, c.root) ∈ E <;> cases p <;>
      simp [pick, EdgeIn, treePaths, e, List.mem_append, show pathEdges ([] : List Nat) =
          [] from rfl] at * <;> grind

private theorem list_head {E : List (Nat × Nat)} (funE : Functional E) {r : Nat} {cs : List RT}
    {y : Nat} :
    (decomp.decompList E r cs).1.head? = some y ↔ (r, y) ∈ E ∧ ∃ c ∈ cs, c.root = y := by
  induction cs with
  | nil => simp [decomp.decompList]
  | cons c cs ih =>
    rw [decomp.decompList]
    rcases e : decomp E c with ⟨d, dr⟩
    rcases f : decomp.decompList E r cs with ⟨p, pr⟩
    rw [f] at ih
    have head := decomp_fst_head? E c
    rw [e] at head
    by_cases pick : (r, c.root) ∈ E
    · simp only [pick, ↓reduceIte, head, Option.some.injEq, List.mem_cons,
        exists_eq_or_imp]; constructor
      · rintro rfl; exact ⟨pick, Or.inl rfl⟩
      · intro h; exact funE _ _ _ pick h.1
    · simp [pick, ih]; grind

private theorem list_nonempty (E : List (Nat × Nat)) (r : Nat) (cs : List RT)
    (child : ∀ c ∈ cs, ∀ p ∈ treePaths E c, p ≠ []) : ∀ q ∈ (decomp.decompList E r cs).2,
        q ≠ [] := by
  induction cs with
  | nil => simp [decomp.decompList]
  | cons c cs ih =>
    have first := child c List.mem_cons_self
    have rest := ih (fun k hk => child k (List.mem_cons_of_mem c hk))
    rw [decomp.decompList]
    rcases e : decomp E c with ⟨d, dr⟩
    rcases f : decomp.decompList E r cs with ⟨p, pr⟩
    rw [f] at rest; simp only [treePaths, e, List.mem_cons] at first
    by_cases pick : (r, c.root) ∈ E <;> cases p <;>
      simp [pick] <;> grind

private theorem shape_paths (E : List (Nat × Nat)) (funE : Functional E) (t : RT) :
    (∀ x y, EdgeIn (treePaths E t) x y ↔ (x, y) ∈ E ∧ ParentChild x y t) ∧
    ∀ p ∈ treePaths E t, p ≠ [] := by
  induction t using EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rcases f : decomp.decompList E r cs with ⟨p, pr⟩
    have eq : treePaths E (.node r cs) = (r :: p) :: pr := by simp [treePaths, decomp, f]
    rw [eq]
    constructor
    · intro x y
      have he := list_head funE (r := r) (cs := cs) (y := y); rw [f] at he
      have hi := list_internal E r cs x y; rw [f] at hi; dsimp only at hi
      rw [edge_prepend, he, hi, parentChild_node, parentChildList_iff]
      constructor
      · rintro (⟨rfl, hy, hk⟩ | ⟨k, hk, hh⟩)
        · exact ⟨hy, .inl ⟨rfl, hk⟩⟩
        · obtain ⟨hy, hp⟩ := ((ih _ hk).1 x y).mp hh; exact ⟨hy, .inr ⟨k, hk, hp⟩⟩
      · rintro ⟨e, ⟨rfl, hc⟩ | ⟨c, hc, hp⟩⟩
        · exact .inl ⟨rfl, e, hc⟩
        · exact .inr ⟨c, hc, ((ih _ hc).1 x y).mpr ⟨e, hp⟩⟩
    · have non := list_nonempty E r cs (fun c hc => (ih c hc).2)
      rw [f] at non
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact non q hq

private theorem state_edges {f : State Nat} (val : f.Valid) {x y : Nat} :
    EdgeIn f.paths x y ↔ (x, y) ∈ f.preferred := by
  have func : Functional f.preferred := fun a b c h₁ h₂ => congrArg Prod.snd (val.2.2.2 _ h₁ _ h₂
      rfl)
  constructor
  · rintro ⟨p, hp, e⟩; obtain ⟨t, _, pt⟩ := List.mem_flatMap.mp hp
    exact (((shape_paths _ func t).1 x y).mp ⟨p, pt, e⟩).1
  · intro h
    obtain ⟨t, ht, pc⟩ := val.2.2.1 _ h
    obtain ⟨p, hp, e⟩ := ((shape_paths _ func t).1 x y).mpr ⟨h, pc⟩
    exact ⟨p, List.mem_flatMap.mpr ⟨t, ht, hp⟩, e⟩

private theorem unique_record (xs : List (Nat × Option Nat)) (nd : (xs.map Prod.fst).Nodup)
    {x : Nat} {u v : Option Nat} (hu : (x, u) ∈ xs) (hv : (x, v) ∈ xs) : u = v := by
  induction xs with
  | nil => cases hu
  | cons a l ih =>
    obtain ⟨notin, nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with eq | hv
    · exact congrArg Prod.snd eq.symm
    · exact False.elim (notin (List.mem_map.mpr ⟨_, hv, rfl⟩))
    · exact False.elim (notin (List.mem_map.mpr ⟨_, hu, show x = a.1 from congrArg Prod.fst eq⟩))
    · exact ih nd' hu hv

private theorem records_function {f : State Nat} (v : f.Valid) {x u u'} :
    (x, u) ∈ records f → (x, u') ∈ records f → u = u' := unique_record _ (record_keys f ▸ v.1)

private def trace (u : Option Nat) : List Nat → List (Nat × Option Nat)
  | [] => []
  | x :: xs => (x, u) :: trace (some x) xs

private theorem trace_append (u : Option Nat) (a b : List Nat) :
    trace u (a ++ b) = trace u a ++ trace (a.getLast?.or u) b := by
  induction a generalizing u with
  | nil => simp [trace]
  | cons x xs ih =>
    rw [List.cons_append, trace, ih, trace, List.cons_append]
    by_cases ne : xs = []
    · simp [ne]
    · have eq := List.getLast?_eq_some_getLast ne
      have cons : (x :: xs).getLast? = xs.getLast? := List.getLast?_append_of_ne_nil [x] ne
      rw [cons, eq]; rfl

private theorem trace_split (u : Option Nat) (a r : List Nat) (x : Nat) :
    trace u (a ++ x :: r) = trace u (a ++ [x]) ++ trace (some x) r := by
  have p := trace_append u (a ++ [x]) r; simpa using p

private theorem trace_member {p : List Nat} {u v : Option Nat} {j : Nat} :
    (j, v) ∈ trace u p ↔ (p.head? = some j ∧ v = u) ∨ ∃ x, v = some x ∧ (x, j) ∈ pathEdges p := by
  induction p generalizing u with
  | nil => simp [trace, pathEdges]
  | cons r p ih => simp [trace, ih, edges_cons]; grind

private theorem trace_end {x : Nat} {a : List Nat} : (x, a.getLast?) ∈ trace none (a ++ [x]) := by
  rw [trace_append]; simp [trace]

private theorem trace_unique_prefix {f : State Nat} (vf : f.Valid) (a b : List Nat) (x : Nat)
    (ha : trace none (a ++ [x]) ⊆ records f) (hb : trace none (b ++ [x]) ⊆ records f) : a = b := by
  have leq := records_function vf (ha trace_end) (hb trace_end)
  rcases List.eq_nil_or_concat a with rfl | ⟨a', y, rfl⟩
  · exact (List.getLast?_eq_none_iff.mp leq.symm).symm
  · simp only [List.concat_eq_append] at leq ha ⊢
    rw [List.getLast?_concat] at leq
    obtain ⟨b', rfl⟩ := List.getLast?_eq_some_iff.mp leq.symm
    apply congrArg (· ++ [y])
    apply trace_unique_prefix vf a' b' y
    · intro j hj; apply ha; rw [trace_append]; exact List.mem_append_left _ hj
    · intro j hj; apply hb; rw [trace_append]; exact List.mem_append_left _ hj
termination_by a.length

private theorem path_trace {f : State Nat} {t : RT} {y : Nat} {p : List Nat}
    (ht : t ∈ f.forest) (hp : rootPath y t = some p) : trace none p ⊆ records f := by
  intro j hj
  rcases j with ⟨a, u⟩
  rcases trace_member.mp hj with ⟨hd, rfl⟩ | ⟨x, rfl, e⟩
  · have r := head?_rootPath hp
    exact record_none.mpr ⟨t, ht, Option.some.inj (r.symm.trans hd)⟩
  · apply record_some.mpr ⟨t, ht, ?_⟩
    obtain ⟨pre, post, rfl⟩ := edge_split.mp e
    have pairs := isChain_parentChild_rootPath hp
    have suffix := pairs.suffix (List.suffix_append pre _)
    exact (List.isChain_cons_cons.mp suffix).1

private theorem is_root_path {f : State Nat} {x : Nat} {p : List Nat} {t : RT}
    (vf : f.Valid) (ht : findTree x f.forest = some t) (seen : trace none p ⊆ records f)
    (last : p.getLast? = some x) : rootPath x t = some p := by
  obtain ⟨mem, xmem⟩ := findTree_eq_some_spec ht
  obtain ⟨q, hr⟩ := rootPath_eq_some_of_mem xmem
  obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨b, rfl⟩ := List.getLast?_eq_some_iff.mp (getLast?_rootPath hr)
  have e := trace_unique_prefix vf a b x seen (path_trace mem hr)
  simpa [e] using hr

-- Reference correctness of access

private def compPaths (A : List Part) := A.map (fun c => keys c.tree)

private def rowsAt (A : List Part) (r : Nat × Option Nat) := ∃ c ∈ A, r ∈ trace c.up (keys c.tree)

private def solidAt (A : List Part) (x y : Nat) := ∃ c ∈ A, (x, y) ∈ pathEdges (keys c.tree)

private structure Tracks (h : Heap M) (s : Spec M) (A : List Part) (m : Nat → Nat) : Prop where
  inv : Inventory h s.weight A m
  valid : s.trees.Valid
  size : h.cells.size = s.count
  allocated : ∀ {x}, s.trees.Mem x ↔ x < s.count
  identity : ∀ t ∈ s.trees.forest, s.weight t.root = 1
  parents : ∀ r, rowsAt A r → r ∈ records s.trees
  solid : ∀ {x y}, solidAt A x y ↔ (x, y) ∈ s.trees.preferred

private theorem solid_edges {A : List Part} {x y : Nat} : EdgeIn (compPaths A) x y ↔
    solidAt A x y := by
  simp [EdgeIn, compPaths, solidAt]

private theorem tracks_rep {h : Heap M} {s A m} (ok : Tracks h s A m) : Represents h s := by
  refine ⟨ok.valid, ok.size, fun x => ok.allocated (x := x), ok.identity, ?_⟩
  intro p hp
  have fnd : s.trees.paths.flatten.Nodup := by simpa using State.nodup_paths_flatMap ok.valid
  have gnd : (compPaths A).flatten.Nodup := by simpa [compPaths, domain, List.flatMap_def] using
      ok.inv.nd
  have verts (x) (hx : x ∈ s.trees.paths.flatten) : x ∈ (compPaths A).flatten := by
    have hf := (State.mem_paths_flatMap (s := s.trees) (v := x)).mp (by simpa using hx)
    have inH := ok.allocated.mp (List.mem_flatMap.mp hf)
    simpa [compPaths, domain, List.flatMap_def] using ok.inv.complete.mpr (ok.size ▸ inH)
  have edges (x y : Nat) : EdgeIn s.trees.paths x y ↔ EdgeIn (compPaths A) x y :=
    (state_edges ok.valid).trans (ok.solid.symm.trans solid_edges.symm)
  obtain ⟨t, _, pt⟩ := List.mem_flatMap.mp hp
  have funE : Functional s.trees.preferred := fun a b c e f => congrArg Prod.snd (ok.valid.2.2.2 _
      e _ f rfl)
  have ne := (shape_paths _ funE t).2 p pt
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (same_components fnd gnd edges verts hp ne)
  refine ⟨c.tree, c.up, eq, image_iff.mp (ok.inv.im _ hc), ?_⟩
  obtain ⟨x, xs, hp'⟩ := List.exists_cons_of_ne_nil ne
  have tag := ok.parents (x, c.up) ⟨c, hc, by rw [eq, hp']; simp [trace]⟩
  cases e : c.up with
  | none =>
    rw [e, record_none] at tag
    obtain ⟨t, ht, hr⟩ := tag
    exact ⟨t, ht, x, by simp [hp'], hr⟩
  | some y =>
    rw [e, record_some] at tag
    obtain ⟨t, ht, hr⟩ := tag
    exact ⟨t, ht, x, by simp [hp'], hr⟩

private theorem aux_keys (x : Nat) (a b : Tree) (fs : List Frame) :
    keys (bottomUpSplayAux x a b fs).1 = keys (assemble (.node x a b) fs) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases fs with
    | nil => cases f <;> simp [assemble, enclose, join, fk, fd, sib, bottomUpSplayAux, keys,
        List.append_assoc]
    | cons g fs =>
      rw [double_aux]
      refine (aux_keys x _ _ fs).trans (keys_assemble fs ?_)
      cases f <;> cases g <;> simp [pairState, enclose, join, fk, fd, sib, keys, List.append_assoc]
termination_by fs.length

private theorem slice_keys (s : Slice) : keys s.tree = keys s.halves.1 ++
    s.x :: keys s.halves.2 := by
  have e := aux_keys s.x s.a s.b s.frames
  change keys s.result.1 = keys s.tree at e
  rw [slice_root] at e
  exact e.symm.trans (BinarySearchTree.inorder_node ..)

private theorem rows_cons {c : Part} {A : List Part} {r} : rowsAt (c :: A) r ↔ r ∈ trace c.up
    (keys c.tree) ∨ rowsAt A r := by
  simp [rowsAt]

private theorem rows_append {A B : List Part} {r} : rowsAt (A ++ B) r ↔ rowsAt A r ∨ rowsAt B r :=
    by
  simp [rowsAt, List.mem_append]; grind

private theorem rows_box {t : Tree} {u : Option Nat} {r} : rowsAt (box t u) r ↔ r ∈ trace u
    (keys t) := by
  cases t <;> simp [box, rowsAt, keys, trace]

private theorem rows_perm {A B : List Part} (e : A.Perm B) {r} : rowsAt A r ↔ rowsAt B r := by
  simp only [rowsAt, e.mem_iff]

private theorem route_rows {ss : List Slice} {z : Tree} {R : List Part} {tag} :
    rowsAt (⟨joinedAll z ss, none⟩ :: scraps R ss) tag ↔ rowsAt (itinerary ss ++
        (box z (tip ss) ++ R)) tag := by
  induction ss generalizing z R with
  | nil => simp [rows_cons, rows_append, rows_box, itinerary, joinedAll, scraps, tip]
  | cons s ss ih =>
    change rowsAt (⟨joinedAll (s.joined z) ss, none⟩ :: scraps (box s.halves.2 (some s.x) ++
        R) ss) tag ↔ _
    rw [ih]
    change _ ↔ rowsAt (listed s ss :: (itinerary ss ++ (box z (some s.x) ++ R))) tag
    simp only [rows_cons, rows_append, rows_box, listed]
    rw [slice_keys, show keys (s.joined z) = keys s.halves.1 ++ s.x :: keys z by simp
        [Slice.joined, keys],
      trace_split _ _ (keys z), trace_split _ _ (keys s.halves.2)]
    simp only [List.mem_append]; tauto

private theorem solid_cons {c : Part} {A : List Part} {x y : Nat} :
    solidAt (c :: A) x y ↔ (x, y) ∈ pathEdges (keys c.tree) ∨ solidAt A x y := by simp [solidAt]

private theorem solid_append {A B : List Part} {x y : Nat} : solidAt (A ++ B) x y ↔
    solidAt A x y ∨ solidAt B x y := by
  simp [solidAt, List.mem_append]; grind

private theorem solid_box {t : Tree} (u : Option Nat) {x y : Nat} : solidAt (box t u) x y ↔
    (x, y) ∈ pathEdges (keys t) := by
  cases t <;> simp [box, solidAt, keys, pathEdges]

private theorem solid_perm {A B : List Part} (p : A.Perm B) {x y} : solidAt A x y ↔
    solidAt B x y := by
  simp only [solidAt, p.mem_iff]

private theorem joined_mem {ss : List Slice} {z : Tree} {j : Nat} :
    j ∈ keys (joinedAll z ss) ↔ j ∈ keys z ∨ ∃ s ∈ ss, j = s.x ∨ j ∈ keys s.halves.1 := by
  induction ss generalizing z with
  | nil => simp [joinedAll]
  | cons s ss ih => rw [joinedAll, ih]; simp [Slice.joined, keys]; grind

private theorem drop_edges {x y : Nat} (a : List Nat) {b : List Nat} (out : x ∉ a) :
    (x, y) ∈ pathEdges (a ++ b) ↔ (x, y) ∈ pathEdges b := by
  induction a with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at out
    rw [List.cons_append, edges_cons, ih out.2]; simp [out.1]

private theorem retained_edges {ss : List Slice} {R : List Part} {x y : Nat}
    (out : ∀ s ∈ ss, x ≠ s.x ∧ x ∉ keys s.halves.1) :
    solidAt (scraps R ss) x y ↔ solidAt (itinerary ss ++ R) x y := by
  induction ss generalizing R with
  | nil => rfl
  | cons s ss ih =>
    rw [scraps, ih (fun q hq => out q (List.mem_cons_of_mem _ hq))]
    change _ ↔ solidAt (listed s ss :: (itinerary ss ++ R)) x y
    simp only [solid_append, solid_box, solid_cons, listed, slice_keys, drop_edges _ (out s
        List.mem_cons_self).2,
      edges_cons, (out s List.mem_cons_self).1, false_and, false_or]
    tauto

private theorem edge_start {p : List Nat} {x y : Nat} (e : (x, y) ∈ pathEdges p) : x ∈ p := by
  obtain ⟨a, b, rfl⟩ := edge_split.mp e; simp

private theorem tracked_access {h : Heap M} {s : Spec M} {A m} (ok : Tracks h s A m)
    {x : Nat} {t : RT} (found : findTree x s.trees.forest = some t) :
    ∃ g a R n, let q := keys (.node x a .nil)
      h.expose x = some g ∧ rootPath x t = some q ∧ Tracks g {s with trees := s.trees.access x}
        (⟨.node x a .nil, none⟩ :: R) n ∧
      g.work + balance n (⟨.node x a .nil, none⟩ :: R) ≤ h.work + balance m A + 5 +
          22 * h.cells.size.log2 := by
  obtain ⟨ft, xt⟩ := findTree_eq_some_spec found
  have hx := ok.allocated.mp ⟨t, ft, xt⟩
  obtain ⟨i, is, R, g, a, xi, perm, run, ord, post, cost⟩ := full_expose ok.inv x (ok.size ▸ hx)
  let v := BinaryTree.node x a .nil
  let P : Part := ⟨v, none⟩
  let tail := scraps R (i :: is)
  have parentRows (r) (hr : rowsAt (P :: tail) r) := by
    have h₁ := rows_cons.mp hr
    change r ∈ trace none (keys v) ∨ rowsAt tail r at h₁
    rw [show keys v = _ from ord] at h₁
    have h₂ := (route_rows (ss := i :: is) (z := .nil) (R := R) (tag := r)).mp (rows_cons.mpr h₁)
    change rowsAt (itinerary (i :: is) ++ R) r at h₂
    exact ok.parents r ((rows_perm perm).mpr h₂)
  have path : rootPath x t = some (keys v) := is_root_path ok.valid found
    (fun j hj => parentRows j (rows_cons.mpr (.inl hj))) (by simp [v, keys])
  obtain ⟨_, _, cross⟩ := List.nodup_append.mp post.nd
  have oldOff (j k : Nat) (out : j ∉ keys v) : solidAt tail j k ↔ solidAt A j k := by
    apply (retained_edges (ss := i :: is) ?_).trans (solid_perm perm).symm
    intro l hl
    have absent : ¬(j = l.x ∨ j ∈ keys l.halves.1) := fun e => out (ord ▸ joined_mem.mpr
        (.inr ⟨l, hl, e⟩))
    exact not_or.mp absent
  have char (j k : Nat) : solidAt (P :: tail) j k ↔
      ((j, k) ∈ pathEdges (keys v) ∨ ((j, k) ∈ s.trees.preferred ∧ j ∉ keys v)) := by
    rw [solid_cons]
    apply or_congr_right
    constructor
    · rintro ⟨c, mem, arc⟩
      have ou : j ∉ keys v := fun hj => cross _ hj _ (List.mem_flatMap.mpr ⟨c, mem,
          edge_start arc⟩) rfl
      exact ⟨ok.solid.mp ((oldOff j k ou).mp ⟨c, mem, arc⟩), ou⟩
    · rintro ⟨e, o⟩; exact (oldOff j k o).mpr (ok.solid.mpr e)
  refine ⟨g, a, tail, _, run, path, ?_, cost⟩
  refine ⟨post, State.Valid.access ok.valid, ?_, ?_, ?_, ?_, ?_⟩
  · have sz : g.cells.size = h.cells.size := exposeLoop_size run
    exact sz.trans ok.size
  · intro j; exact State.mem_access_iff.trans ok.allocated
  · intro tree mem; exact ok.identity tree (State.access_forest x ▸ mem)
  · intro r hr; simpa [records, State.access_forest] using parentRows r hr
  · intro j k
    change solidAt (P :: tail) j k ↔ (j, k) ∈ (s.trees.access x).preferred
    rw [char, State.access_eq_of_findTree_rootPath found path]
    simp [or_comm]

-- Empty forests and path queries

private theorem im_same_cells {h g : Heap M} {w u t} (e : h.cells = g.cells) (h₁ : Image h w u t)
    : Image g w u t :=
  image_frame h₁ (congrArg Array.size e.symm) (fun _ _ => by simp [Heap.cell, e])

private theorem tracks_same_cells {h g : Heap M} {s A m} (ok : Tracks h s A m) (e : h.cells =
    g.cells) : Tracks g s A m := by
  have sz : h.cells.size = g.cells.size := congrArg Array.size e
  refine {ok with size := sz ▸ ok.size, inv := ?_}
  exact {ok.inv with
    im := fun c hc => im_same_cells e (ok.inv.im c hc)
    complete := fun {j} => sz ▸ ok.inv.complete (x := j)
    parent := fun c hc j hj => sz ▸ ok.inv.parent c hc j hj
    roots := sz ▸ ok.inv.roots}

private theorem tracks_empty : Tracks ({} : Heap M) ({} : Spec M) [] (fun _ => 1) := by
  constructor
  · constructor <;> simp [domain, lab]
  · exact (represents_empty (M := M)).1
  · rfl
  · exact fun {x} => (represents_empty (M := M)).2.2.1 x
  · simp
  · simp [rowsAt]
  · simp [solidAt]

private theorem monotone_splay {h g : Heap M} {x fuel} (hs : Heap.splayLoop x fuel h =
    some g) : h.work ≤ g.work := by
  induction fuel generalizing h with
  | zero => simp [Heap.splayLoop] at hs
  | succ fuel ih =>
    unfold Heap.splayLoop at hs; split at hs
    · cases hs; simp [Heap.tick]
    · split at hs
      · cases hs; simp [Heap.tick, (rotate_counters ..).2]; omega
      · split at hs <;> have e := ih hs <;> simp only [(rotate_counters ..).2] at e <;> omega

private theorem monotone_expose {h g : Heap M} {x fuel v z} (e : Heap.exposeLoop x fuel h v z =
    some g) : h.work ≤ g.work := by
  induction fuel generalizing h v z with
  | zero => simp [Heap.exposeLoop] at e
  | succ fuel ih =>
    cases sp : h.splay v with
    | none => simp [Heap.exposeLoop, sp] at e
    | some f =>
      have m := monotone_splay sp
      have plus := (f.splice_frame v z).1
      cases up : (f.cell v).up with
      | none => simp only [Heap.exposeLoop, sp, Option.bind_eq_bind, Option.bind_some,
          up] at e; have le := monotone_splay e; omega
      | some p => simp only [Heap.exposeLoop, sp, Option.bind_eq_bind, Option.bind_some,
          up] at e; have le := ih e; omega

private theorem value_prod (w : Nat → M) (t : Tree) : value w t = ((keys t).map w).prod := by
  induction t with
  | nil => rfl
  | node x a b iha ihb => simp only [keys, value, mul_assoc, BinarySearchTree.inorder_node,
      List.map_append, List.map_cons, List.prod_append, List.prod_cons] at iha ihb ⊢; rw [iha, ihb]

private theorem aggregate_agrees {s : Spec M} {t : RT} {x : Nat} {p : List Nat}
    (path : rootPath x t = some p) (rwgt : s.weight t.root = 1) : (p.map s.weight).prod =
        (p.tail.map s.weight).prod := by
  have hd := head?_rootPath path
  cases p with
  | nil => rfl
  | cons a b => obtain rfl : a = t.root := Option.some.inj hd; simp [rwgt]

private theorem query_access {h : Heap M} {s : Spec M} {A m x t} (ok : Tracks h s A m)
    (found : findTree x s.trees.forest = some t) :
    ∃ g B n, step h (.access x) = some (g, .done) ∧
      Tracks g {s with trees := s.trees.access x} B n ∧
      g.work + 2 * balance n B ≤ h.work + 2 * balance m A + 11 + 44 * h.cells.size.log2 := by
  have ticked := tracks_same_cells (g := h.tick) ok rfl
  obtain ⟨g, a, R, n, run, _, trk, pay⟩ := tracked_access ticked found
  refine ⟨g, _, n, by simp [step, run], trk, ?_⟩
  have mono := monotone_expose run
  change h.work + 1 ≤ g.work at mono
  change g.work + _ ≤ h.work + 1 + _ + 5 + 22 * h.cells.size.log2 at pay
  omega

private theorem query_aggregate {h : Heap M} {s : Spec M} {A m x t p} (ok : Tracks h s A m)
    (found : findTree x s.trees.forest = some t) (hp : rootPath x t = some p) :
    ∃ g B n, step h (.pathAggregate x) = some (g, .aggregate ((p.tail.map s.weight).prod)) ∧
      Tracks g {s with trees := s.trees.access x} B n ∧
      g.work + 2 * balance n B ≤ h.work + 2 * balance m A + 11 + 44 * h.cells.size.log2 := by
  obtain ⟨g, a, R, n, run, path, trk, pay⟩ := tracked_access (tracks_same_cells (g :=
      h.tick) ok rfl) found
  have im := trk.inv.im _ List.mem_cons_self
  have val := congrArg Cell.summary im.2.1
  change (g.cell x).summary = value s.weight (.node x a .nil) at val
  rw [value_prod, ← Option.some.inj (hp.symm.trans path), aggregate_agrees hp (ok.identity _
      (findTree_eq_some_spec found).1)] at val
  refine ⟨g, _, n, by simp [step, run, val], trk, ?_⟩
  have mono := monotone_expose run
  change h.work + 1 ≤ g.work at mono
  change g.work + _ ≤ h.work + 1 + _ + 5 + 22 * h.cells.size.log2 at pay
  omega

-- Allocation and root queries

private theorem left_zip (x : Nat) (a b : Tree) : ∃ l r fs,
    assemble (.node (firstOnLeft x a).1 l r) fs = .node x a b ∧ fs.length = (firstOnLeft x a).2 :=
        by
  induction a generalizing x b with
  | nil => exact ⟨.nil, b, [], rfl, rfl⟩
  | node k c d ih _ =>
    obtain ⟨l, r, fs, eq, len⟩ := ih k d
    refine ⟨l, r, fs ++ [.left x b], ?_, by simp [firstOnLeft, len]⟩
    rw [assemble_append]
    exact congrArg (fun t => BinaryTree.node x t b) eq

private theorem query_root {h : Heap M} {s : Spec M} {A m x t} (ok : Tracks h s A m)
    (found : findTree x s.trees.forest = some t) :
    ∃ g B n, step h (.findRoot x) = some (g, .vertex t.root) ∧
      Tracks g {s with trees := s.trees.access x} B n ∧
      g.work + 2 * balance n B ≤ h.work + 2 * balance m A + 15 + 60 * h.cells.size.log2 := by
  obtain ⟨f, a, R, n, run, path, trk, pay⟩ := tracked_access (tracks_same_cells (g :=
      h.tick) ok rfl) found
  let T := BinaryTree.node x a .nil
  let P : Part := ⟨T, none⟩
  let depth := (firstOnLeft x a).2
  let v := (firstOnLeft x a).1
  have live : Live f s.weight none T :=
    ⟨trk.inv.im P List.mem_cons_self, component_nd trk.inv List.mem_cons_self, by simp [Boundary]⟩
  obtain ⟨head, db⟩ := first_info x a .nil
  have vr : v = t.root := Option.some.inj (head.symm.trans (head?_rootPath path))
  have dep : depth < f.cells.size := db.trans_le (live_length live)
  let walked := {f with work := f.work + depth + 1}
  have walk : Heap.walkLeft (f.cells.size + 1) f x = some (walked, v) :=
    walk_stored (image_iff.mp live.im) (by omega)
  have trW := tracks_same_cells (g := walked) trk rfl
  obtain ⟨l, r, fs, eq, len⟩ := left_zip x a .nil
  change assemble (.node v l r) fs = T at eq
  have lw : Live walked s.weight none (assemble (.node v l r) fs) := by
    rw [eq]; exact ⟨im_same_cells (h := f) (g := walked) rfl live.im, live.nd, by simp [Boundary]⟩
  obtain ⟨g, final, act⟩ := heap_splay lw
  rw [eq] at act
  obtain ⟨next, charge⟩ := final_access act trW.inv eq
  let B := Part.mk (bottomUpSplayAux v l r fs).1 none :: R
  refine ⟨g, B, n, ?_, ?_, ?_⟩
  · rw [← vr]; simp [step, run, walk, final]
  · refine { trW with inv := next, size := act.size.trans trW.size, parents := ?_, solid := ?_ }
    · intro j hj; apply trW.parents; simpa only [B, rows_cons, act.sameKeys] using hj
    · intro i j; simpa only [B, solid_cons, act.sameKeys] using trW.solid (x := i) (y := j)
  · have lower := monotone_expose run
    change h.work + 1 ≤ f.work at lower
    change f.work + balance n (P :: R) ≤
      h.work + 1 + balance m A + 5 + 22 * h.cells.size.log2 at pay
    have cap := monoRank (cap_part trk.inv P List.mem_cons_self)
    have sz : f.cells.size = h.cells.size := exposeLoop_size (h := h.tick) run
    change (mass n T).log2 ≤ f.cells.size.log2 at cap
    rw [sz] at cap
    have e := act.work
    rw [aux_rotations, len] at e
    change g.work = (f.work + depth + 1) + (depth + 1) at e
    change g.work + balance n B ≤ f.work + depth + 1 + balance n (P :: R) + 2 +
        8 * (mass n T).log2 at charge
    omega

private theorem alloc_tracks {h : Heap M} {s : Spec M} {A m} (ok : Tracks h s A m) :
    let B : List Part := ⟨.node s.count .nil .nil, none⟩ :: A
    step h .makeTree = some (grow h, .vertex s.count) ∧ Tracks (grow h) (growSpec s) B m ∧
    (grow h).work + 2 * balance m B = h.work + 2 * balance m A + 1 := by
  let x := s.count
  let leaf : Tree := .node x .nil .nil
  let P : Part := ⟨leaf, none⟩
  have hs := tracks_rep ok
  obtain ⟨stepEq, _, newRep, wk⟩ := makeTree_refines hs
  have size : (grow h).cells.size = s.count + 1 := newRep.2.1
  have baseSz := ok.size
  have fresh : x ∉ domain A := by rw [ok.inv.complete, ok.size]; exact Nat.lt_irrefl _
  have mx : m x = 1 := by
    rw [ok.inv.weights]
    have zero : lab m A (some x) = 0 := by
      apply List.sum_eq_zero
      intro k hk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      have neq : c.up ≠ some x := fun eq => fresh (ok.inv.complete.mpr (ok.inv.parent c hc x
          (eq ▸ rfl)))
      simp [neq]
    simp [zero]
  have oldCell (i : Nat) (lt : i < h.cells.size) : (grow h).cell i = h.cell i := by
    simp [grow, Heap.cell, Array.getElem?_push_lt lt, getElem?_pos h.cells i lt]
  have oldWeight (i : Nat) (lt : i < h.cells.size) : (growSpec s).weight i = s.weight i := by
    rw [ok.size] at lt; simp [growSpec, Function.update_of_ne lt.ne]
  have dom : domain (P :: A) = x :: domain A := by simp [domain, P, leaf, keys]
  refine ⟨stepEq, ⟨?_, newRep.1, size, fun {x} => newRep.2.2.1 x, newRep.2.2.2.1, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, dom ▸ List.nodup_cons.mpr ⟨fresh, ok.inv.nd⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · have ec : (grow h).cell s.count = singletonCell := by simp [grow, Heap.cell, ←ok.size]
        simp [Image, size, ec, singletonCell, row, value, root, SplayTree.root?, growSpec]
      · exact image_iff.mpr (stores_extend (by omega) oldCell oldWeight (image_iff.mp (ok.inv.im c
          hc)))
    · intro i; rw [dom, List.mem_cons, ok.inv.complete, ok.size, size]; dsimp [x]; omega
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
      · simp [keys]
      · exact ok.inv.nonempty _ hc
    · intro c hc j hj; rcases List.mem_cons.mp hc with rfl | hc
      · cases hj
      · have := ok.inv.parent c hc j hj; omega
    · intro j; simpa [lab_cons, P] using ok.inv.weights j
    · simp [lab_cons, mass, show m s.count = 1 from mx, size, ok.inv.roots, ok.size, Nat.add_comm]
  · intro j hj; rcases rows_cons.mp hj with hl | rest
    · have childEq : j = (x, none) := by simpa [P, leaf, keys, trace] using hl
      rw [childEq, record_none]; exact ⟨.node x [], List.mem_cons_self, rfl⟩
    · exact List.mem_flatMap.mpr (by obtain ⟨t, ht, hj⟩ := List.mem_flatMap.mp (ok.parents _ rest);
                                      exact ⟨t, List.mem_cons_of_mem _ ht, hj⟩)
  · intro i j
    simpa [solid_cons, P, leaf, keys, pathEdges, growSpec] using ok.solid (x := i) (y := j)
  · change (grow h).work + 2 * balance m (P :: A) = _
    simp [wk, balance_cons, P, leaf, bank, pot, mass, virtual, keys, mx]; omega

-- Attaching and detaching roots

private def solo (x : Nat) : Tree := .node x .nil .nil

private def duo (x : Nat) (t : Tree) : Tree := .node x t .nil

private def rootsOf (joined : Bool) (x : Nat) (t : Tree) : List Part :=
  if joined then [⟨duo x t, none⟩] else [⟨solo x, none⟩, ⟨t, none⟩]

private def rehang (h : Heap M) (on : Bool) (x y : Nat) (v : M) : Heap M :=
  let g := h.setUp (some y) (if on then some x else none)
  (g.writeAt x {g.cell x with left := if on then some y else none, weight := v}).pull x

private theorem value_on {w n : Nat → M} {t : Tree} (agree : ∀ j ∈ keys t, n j =
    w j) : value n t = value w t := by
  simp only [value_prod]; rw [List.map_congr_left agree]

private theorem image_payload {h : Heap M} {w n u t} (im : Image h w u t) (agree : ∀ j ∈ keys t,
    n j = w j) :
    Image h n u t := by
  induction t generalizing u with
  | nil => trivial
  | node x a b iha ihb =>
    obtain ⟨hx, cell, ia, ib⟩ := im
    have val := value_on agree
    simp only [keys, BinarySearchTree.inorder_node, List.mem_append, List.mem_cons] at agree
    refine ⟨hx, ?_, iha ia (fun j hj => agree j (.inl hj)), ihb ib (fun j hj =>
        agree j (.inr (.inr hj)))⟩
    rw [cell]; simp [row, val, agree x (.inr (.inl rfl))]

private theorem surgery_local {h : Heap M} {w x y t u} (on : Bool) (v : M) (rt : root t = some y)
    (xt : x ∉ keys t) (nd : (keys t).Nodup) (im : Image h w u t) (hx : x < h.cells.size)
    (up : (h.cell x).up = none) (right : (h.cell x).right = none) :
    let g := rehang h on x y v
    let w' := Function.update w x v
    Image g w' none (.node x (if on then t else .nil) .nil) ∧ Image g w' (if on then some x else
        none) t ∧
    (∀ j, j ≠ x → j ≠ y → g.cell j = h.cell j) ∧ g.cells.size = h.cells.size ∧ g.work = h.work := by
  let z := if on then some x else none
  let left := if on then t else .nil
  let w' := Function.update w x v
  let k := h.setUp (some y) z
  let cell := {k.cell x with left := if on then some y else none, weight := v}
  let p := k.writeAt x cell
  have ymem := root_mem_keys rt.symm
  have ne : x ≠ y := fun eq => xt (eq ▸ ymem)
  have yy := (image_mem im ymem).1
  have sk : k.cells.size = h.cells.size := setUp_size ..
  have sp : p.cells.size = h.cells.size := by simp [p, Heap.writeAt, sk]
  have ek (j : Nat) : k.cell j = if j = y then shiftUp (h.cell j) z else h.cell j := by
    simpa using setUp_cell h (some y) z (by simpa using yy) j
  have ep (j : Nat) := write_cell k (sk ▸ hx) cell j
  have pt : Image p w' z t := by
    refine image_payload (image_shift im nd sp ?_) ?_
    · intro j hj
      have n : j ≠ x := fun eq => xt (eq ▸ hj)
      simp [p, ep, ek, n, rt]
    · exact fun j hj => Function.update_of_ne (show j ≠ x from fun e => xt (e ▸ hj)) ..
  have pRoot : Image (p.pull x) w' none (.node x left .nil) := by
    have leftImage : Image p w' (some x) left := by cases on <;> trivial
    have leftExc : x ∉ keys left := by cases on <;> first | exact xt | simp [left, keys]
    apply pull_image (d := false) (s := (h.cell x).summary) (sp ▸ hx) _ leftImage (by trivial)
        leftExc (by simp [keys])
    change (k.writeAt x cell).cell x = _
    rw [ep]; simp only [ite_true]
    cases on <;> simp [cell, ek, ne, w', rowD, row, left, rt, show root .nil = none from rfl, up,
        right]
  have sz : (p.pull x).cells.size = p.cells.size := by simp [Heap.pull, Heap.writeAt]
  refine ⟨pRoot, image_frame pt sz (fun j hj => pull_other p x j (fun e => xt (e ▸ hj))), ?_,
      sz.trans sp, ?_⟩
  · intro j nx ny
    change (p.pull x).cell j = _; rw [pull_other _ x _ nx]; simp [p, ep, ek, nx, ny]
  · rfl

private theorem root_pool {h : Heap M} {w A m x t R} (ok : Inventory h w A m) {on : Bool}
    (e : A = rootsOf on x t ++ R) :
    x < h.cells.size ∧ x ∉ keys t ∧ (keys t).Nodup ∧
    (∀ j ∈ domain R, j ≠ x ∧ j ∉ keys t) := by
  have nod := ok.nd
  rw [e] at nod
  have joined (j) : j ∈ domain (rootsOf on x t ++ R) ↔ j = x ∨ j ∈ keys t ∨ j ∈ domain R := by
    cases on <;> simp [rootsOf, domain, solo, duo, keys]; tauto
  refine ⟨ok.complete.mp (e ▸ (joined x).mpr (.inl rfl)), ?_⟩
  cases on <;> simp [rootsOf, domain, solo, duo, keys, List.nodup_append] at nod ⊢ <;> grind

private theorem root_lab (m : Nat → Nat) (on : Bool) (x : Nat) (t : Tree) (u : Option Nat) :
    lab m (rootsOf on x t) u = if u = none then m x + mass m t else 0 := by
  cases on <;> cases u <;> simp [rootsOf, lab, mass, duo, solo]

private theorem root_dom (on : Bool) (x : Nat) (t : Tree) : (domain (rootsOf on x t)).Perm
    (x :: keys t) := by
  cases on
  · simp [rootsOf, domain, solo, keys]
  · simp [rootsOf, domain, duo, keys]

private theorem rehang_stock {h : Heap M} {w m x y t R} (on : Bool) (v : M) (rt : root t = some y)
    (ok : Inventory h w (rootsOf (!on) x t ++ R) m) :
    Inventory (rehang h on x y v) (Function.update w x v) (rootsOf on x t ++ R) m ∧
    (rehang h on x y v).work = h.work ∧ (rehang h on x y v).cells.size = h.cells.size := by
  obtain ⟨hx, xt, nd, separate⟩ := root_pool ok rfl
  have pre : Image h w none (.node x (if on then .nil else t) .nil) ∧
      Image h w (if on then none else some x) t := by
    cases on with
    | false =>
      have p := ok.im (⟨duo x t, none⟩) List.mem_cons_self
      exact ⟨p, p.2.2.1⟩
    | true => exact ⟨ok.im (⟨solo x, none⟩) List.mem_cons_self, ok.im (⟨t,
        none⟩) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have ec := pre.1.2.1
  obtain ⟨j', t', off, sz, wk⟩ :=
    surgery_local on v rt xt nd pre.2 hx (by rw [ec]; rfl) (by rw [ec]; rfl)
  refine ⟨?_, wk, sz⟩
  have labSame (u : Option Nat) : lab m (rootsOf on x t ++ R) u = lab m (rootsOf (!on) x t ++
      R) u := by
    simp [lab_append, root_lab]
  have dp := ((root_dom (!on) x t).trans (root_dom on x t).symm).append_right (domain R)
  refine raw_inv ok (by simpa only [dom_append] using dp) sz ?_ ?_ ?_
    (fun i => (labSame (some i)) ▸ ok.weights i) (labSame none)
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · cases on <;> simp only [rootsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hc <;> rcases hc with rfl | rfl <;> assumption
    · have sep (i : Nat) (hi : i ∈ keys c.tree) := separate i (List.mem_flatMap.mpr ⟨c, hc, hi⟩)
      apply image_payload (w := w) (image_frame (ok.im c (List.mem_append_right _ hc)) sz ?_)
      · exact fun i hi => Function.update_of_ne (sep _ hi).1 ..
      · exact fun i hi => off i (sep _ hi).1 (fun eq => (sep _ hi).2 (eq ▸ root_mem_keys rt.symm))
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have n : keys t ≠ [] := List.ne_nil_of_mem (root_mem_keys rt.symm)
      cases on with
      | false => simp only [rootsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl
                 · simp [solo, keys]
                 · exact n
      | true => simp [rootsOf] at hc; subst c; simp [duo, keys]
    · exact ok.nonempty c (List.mem_append_right _ hc)
  · intro c hc j hj; rw [sz]
    rcases List.mem_append.mp hc with hc | hc
    · cases on <;> simp [rootsOf] at hc <;> grind
    · exact ok.parent c (List.mem_append_right _ hc) j hj

private theorem pool_balance (m : Nat → Nat) (x : Nat) (t : Tree) :
    balance m (rootsOf true x t) + 3 * (m x).log2 = balance m (rootsOf false x t) +
        3 * (mass m (duo x t)).log2 := by
  simp [rootsOf, balance, duo, solo, bank, pot, mass, virtual, keys]; omega

private theorem rehang_budget {h : Heap M} {w m x y t R} (on : Bool) (v : M) (rt : root t = some y)
    (ok : Inventory h w (rootsOf (!on) x t ++ R) m) :
    let g := rehang h on x y v
    g.work + 2 * balance m (rootsOf on x t ++ R) ≤ h.work + 2 * balance m (rootsOf (!on) x t ++ R) +
      6 * h.cells.size.log2 := by
  obtain ⟨post, wk, sz⟩ := rehang_stock on v rt ok
  have num := pool_balance m x t
  simp only [balance_append, wk]
  cases on with
  | true =>
    have bound := monoRank (cap_part post (⟨duo x t, none⟩) List.mem_cons_self)
    rw [sz] at bound; change (mass m (duo x t)).log2 ≤ _ at bound
    change h.work + 2 * (balance m (rootsOf true x t) + _) ≤ h.work + 2 * (balance m (rootsOf
        false x t) + _) + _
    omega
  | false =>
    have le := monoRank (show m x ≤ mass m (duo x t) by simp [duo, mass])
    change h.work + 2 * (balance m (rootsOf false x t) + _) ≤ h.work + 2 * (balance m (rootsOf
        true x t) + _) + _
    omega

-- Represented parent changes

private def recSet (v : Nat) (u : Option Nat) (r : Nat × Option Nat) := if r.1 = v then (v,
    u) else r

private theorem record_mem_iff {f : State Nat} {j : Nat} : (∃ u, (j, u) ∈ records f) ↔ f.Mem j := by
  have e : j ∈ (records f).map Prod.fst ↔ f.Mem j := by rw [record_keys]; exact List.mem_flatMap
  rw [← e, List.mem_map]; constructor
  · rintro ⟨u, h⟩; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨k, u⟩, h, rfl⟩; exact ⟨u, h⟩

private theorem delta_forward {f g : State Nat} {v u} (vf : f.Valid) (d : Delta f g v u)
    {r : Nat × Option Nat} (old : r ∈ records f) : recSet v u r ∈ records g := by
  rcases r with ⟨j, p⟩
  by_cases eq : j = v
  · simpa [recSet, eq] using d.changed
  · have hj := (record_mem_iff (f := f) (j := j)).mp ⟨p, old⟩
    obtain ⟨q, qr⟩ := (record_mem_iff (f := g) (j := j)).mpr (d.names.mpr hj)
    obtain rfl := records_function vf old (d.inherited _ qr eq)
    simpa [recSet, eq] using qr

-- Link and cut on the physical heap

private theorem trace_vertex {j : Nat × Option Nat} {u p} (h : j ∈ trace u p) : j.1 ∈ p := by
  induction p generalizing u with
  | nil => simp [trace] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem arc_target {x y : Nat} {p : List Nat} (e : (x, y) ∈ pathEdges p) : y ∈ p := by
  obtain ⟨a, b, rfl⟩ := edge_split.mp e; simp

private theorem edge_snoc {p : List Nat} {v i j : Nat} :
    (i, j) ∈ pathEdges (p ++ [v]) ↔ (i, j) ∈ pathEdges p ∨ (p.getLast? = some i ∧ j = v) := by
  induction p with
  | nil => simp [pathEdges]
  | cons x p ih =>
    cases p with
    | nil => simp [pathEdges, eq_comm]
    | cons k r =>
      change (i, j) ∈ (x, k) :: pathEdges ((k :: r) ++ [v]) ↔ (i, j) ∈ (x, k) :: pathEdges (k ::
          r) ∨ _
      simp; tauto

private theorem root_tags {on : Bool} {v : Nat} {t : Tree} {r} : rowsAt (rootsOf on v t) r ↔
    r ∈ trace none (keys t) ∨ r = (v, if on then (keys t).getLast? else none) := by
  cases on <;> simp [rootsOf, rowsAt, solo, duo, keys, trace_append, trace, or_comm]

private theorem root_arcs {on : Bool} {v : Nat} {t : Tree} {i j : Nat} : solidAt (rootsOf on v t)
    i j ↔
    (i, j) ∈ pathEdges (keys t) ∨ on = true ∧ (keys t).getLast? = some i ∧ j = v := by
  cases on <;> simp [rootsOf, solidAt, solo, duo, keys, pathEdges, edge_snoc]

private theorem projected_valid {f : State Nat} {A : List Part} (dn : (domain A).Nodup)
    (nd : (f.forest.flatMap EulerTourTree.Tree.vertices).Nodup) (ep : f.preferred.Nodup)
    (er : ∀ i j, solidAt A i j ↔ (i, j) ∈ f.preferred) (pr : ∀ tag, rowsAt A tag →
        tag ∈ records f) : f.Valid := by
  refine ⟨nd, ep, ?_, ?_⟩
  · rintro ⟨x, y⟩ h; obtain ⟨c, hc, arc⟩ := (er x y).mpr h
    exact record_some.mp (pr _ ⟨c, hc, trace_member.mpr (.inr ⟨x, rfl, arc⟩)⟩)
  · rintro ⟨x, y⟩ e ⟨z, k⟩ h eq
    change x = z at eq; subst z
    obtain ⟨a, b, one⟩ := occurs_edge.mp (solid_edges.mpr ((er x y).mpr e))
    obtain ⟨u, v, two⟩ := occurs_edge.mp (solid_edges.mpr ((er x k).mpr h))
    have nd' : (compPaths A).flatten.Nodup := by simpa [compPaths, domain, List.flatMap_def] using
        dn
    have same := (occurrence_unique nd' one two).2
    exact Prod.ext rfl (List.cons.inj same).1

private theorem connected_rehang {h : Heap M} {s : Spec M} {m x y z t R f} (on : Bool) (v : M)
    (ok : Tracks h s (rootsOf (!on) x t ++ R) m) (rt : root t = some y) (last : (keys t).getLast?
        = some z)
    (d : Delta s.trees f x (if on then some z else none)) (top : (f.forest.flatMap
        EulerTourTree.Tree.vertices).Nodup)
    (nd : f.preferred.Nodup) (prf : ∀ i j, (i, j) ∈ f.preferred ↔
      if on then ((i, j) ∈ s.trees.preferred ∨ (i = z ∧ j = x)) else ((i, j) ∈ s.trees.preferred ∧
          j ≠ x))
    (reset : on = false → v = 1) :
    Tracks (rehang h on x y v) {s with trees := f, weight := Function.update s.weight x v}
        (rootsOf on x t ++ R) m := by
  obtain ⟨inv, _, size⟩ := rehang_stock on v rt ok.inv
  obtain ⟨_, xt, _, sep⟩ := root_pool ok.inv rfl
  have sub (r : Nat × Option Nat) (rows : rowsAt (rootsOf on x t ++ R) r) : r ∈ records f := by
    rcases rows_append.mp rows with h | h
    · rcases root_tags.mp h with tr | rfl
      · have orig := ok.parents r (rows_append.mpr (.inl (root_tags.mpr (.inl tr))))
        have ne : r.1 ≠ x := fun e => xt (e ▸ trace_vertex tr)
        simpa [recSet, ne] using delta_forward ok.valid d orig
      · simpa [last] using d.changed
    · have orig := ok.parents r (rows_append.mpr (.inr h))
      obtain ⟨c, hc, tag⟩ := h
      have ne := (sep _ (List.mem_flatMap.mpr ⟨c, hc, trace_vertex tag⟩)).1
      simpa [recSet, ne] using delta_forward ok.valid d orig
  have arcs (i j : Nat) : solidAt (rootsOf on x t ++ R) i j ↔ (i, j) ∈ f.preferred := by
    rw [prf, ← ok.solid, solid_append, solid_append, root_arcs, root_arcs, last]
    by_cases eq : j = x
    · have nt : (i, j) ∉ pathEdges (keys t) := fun e => xt (eq ▸ arc_target e)
      have nr : ¬solidAt R i j := by
        rintro ⟨c, hc, row⟩
        exact (sep j (List.mem_flatMap.mpr ⟨c, hc, arc_target row⟩)).1 eq
      subst j; cases on <;> simp [nt, nr, eq_comm]
    · cases on <;> simp [eq]
  refine ⟨inv, projected_valid inv.nd top nd arcs sub, size.trans ok.size,
    fun {_} => d.names.trans ok.allocated, ?_, sub, fun {i j} => arcs i j⟩
  intro tree mem
  have tag := record_none.mpr ⟨_, mem, rfl⟩
  by_cases eq : tree.root = x
  · cases on with
    | false => simp [eq, reset rfl]
    | true => rw [eq] at tag; have e := unique_record _ (record_keys f ▸ top) tag d.changed; cases e
  · have old := record_none.mp (d.inherited _ tag eq)
    obtain ⟨t, ht, rootEq⟩ := old
    change Function.update s.weight x v tree.root = 1
    rw [Function.update_of_ne eq, ←rootEq, ok.identity _ ht]

private theorem delta_forest {a b c e : State Nat} {x u} (d : Delta a b x u) (ac : a.forest =
    c.forest)
    (beq : b.forest = e.forest) : Delta c e x u := by
  obtain ⟨names, chg, inh⟩ := d
  refine ⟨?_, by simpa [records, beq] using chg,
    by simpa [records, ac, beq] using inh⟩
  intro j
  simpa [State.Mem, ac, beq] using names (j := j)

private theorem tracks_perm {h : Heap M} {s m A B} (tr : Tracks h s A m) (p : A.Perm B) : Tracks h
    s B m :=
  {tr with inv := inv_perm tr.inv p, parents := fun r hr => tr.parents r ((rows_perm p).mpr hr),
           solid := (solid_perm p).symm.trans tr.solid}

private theorem empty_keys {t : Tree} : keys t = [] ↔ t = .nil := by cases t <;> simp [keys]

private theorem singleton_shape {t : Tree} {x : Nat} (e : keys t = [x]) : t = solo x := by
  cases t with
  | nil => simp [keys] at e
  | node p a b =>
    have len := congrArg List.length e
    simp only [keys, BinarySearchTree.inorder_node, List.length_append, List.length_cons,
        List.length_nil, zero_add] at len
    obtain ⟨al, bl⟩ : (keys a).length = 0 ∧ (keys b).length = 0 := by
      change (keys a).length + ((keys b).length + 1) = 1 at len
      omega
    obtain rfl := empty_keys.mp (List.length_eq_zero_iff.mp al)
    obtain rfl := empty_keys.mp (List.length_eq_zero_iff.mp bl)
    simpa [solo, keys] using e

private theorem singleton_part {h : Heap M} {s A m x} (ok : Tracks h s A m) (rootX : (x,
    none) ∈ records s.trees)
    (out : ∀ k, (x, k) ∉ s.trees.preferred) : (⟨solo x, none⟩ : Part) ∈ A := by
  have hx := record_mem_iff.mp ⟨none, rootX⟩
  obtain ⟨c, hc, xc⟩ := pick_part ok.inv (ok.size ▸ ok.allocated.mp hx)
  obtain ⟨a, b, eq⟩ := List.append_of_mem xc
  have tag : rowsAt A (x, a.getLast?.or c.up) := by
    refine ⟨c, hc, ?_⟩
    rw [eq, trace_append]
    exact List.mem_append_right _ List.mem_cons_self
  have e := records_function ok.valid (ok.parents _ tag) rootX
  cases last : a.getLast? with
  | some z => simp [last] at e
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp last
    simp only [List.getLast?_nil, Option.none_or] at e
    cases b with
    | nil =>
      have tr := singleton_shape eq
      cases c; simp_all
    | cons k b => exact False.elim (out k (ok.solid.mp ⟨c, hc,
        by rw [eq]; exact List.mem_cons_self⟩))

private theorem cut_step {h : Heap M} {s A m x t} (ok : Tracks h s A m) (ft : findTree x
    s.trees.forest = some t)
    (nonroot : t.root ≠ x) :
    ∃ g B n, step h (.cut x) = some (g, .done) ∧ Tracks g
      { s with
          trees := {s.trees.cut x with preferred := (s.trees.access x).preferred.filter (fun e =>
              e.2 != x)}
          weight := Function.update s.weight x 1 } B n ∧
      g.work + 2 * balance n B ≤ h.work + 2 * balance m A + 11 + 50 * h.cells.size.log2 := by
  obtain ⟨f, a, R, n, run, path, trk, pay⟩ := tracked_access (tracks_same_cells (g :=
      h.tick) ok rfl) ft
  let F : State Nat := { s.trees.cut x with
    preferred := (s.trees.access x).preferred.filter (fun e => e.2 != x) }
  have ne : a ≠ .nil := by
    rintro rfl
    have hd := head?_rootPath path; simp [keys] at hd; exact nonroot hd.symm
  obtain ⟨y, rt⟩ : ∃ y, root a = some y := by cases a <;> first | contradiction | exact ⟨_, rfl⟩
  obtain ⟨z, las⟩ : ∃ z, (keys a).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (fun e =>
      ne (empty_keys.mp e))⟩
  have tpre : Tracks f {s with trees := s.trees.access x} (rootsOf (!false) x a ++ R) n := trk
  have d : Delta (s.trees.access x) F x none := delta_forest (cut_delta ok.valid ft nonroot)
      (State.access_forest ..).symm rfl
  have next := connected_rehang false (1 : M) tpre rt las d (f := F) ((State.Valid.cut (x :=
      x) ok.valid).1)
    (trk.valid.2.1.filter _) (by intro i j; simp [F]) (fun _ => rfl)
  have budget := rehang_budget false (1 : M) rt tpre.inv
  have im := trk.inv.im _ List.mem_cons_self
  have child : (f.cell x).left = some y := by rw [im.2.1]; exact rt
  refine ⟨_, _, n, ?_, next, ?_⟩
  · simp [step, run, child, rehang]
  · have mono := monotone_expose run
    change h.work + 1 ≤ f.work at mono
    have sz : f.cells.size = h.cells.size := exposeLoop_size (h := h.tick) run
    rw [sz] at budget
    change f.work + balance n (rootsOf (!false) x a ++ R) ≤ h.work + 1 + balance m A + 5 +
        22 * h.cells.size.log2 at pay
    omega

private theorem link_step {h : Heap M} {s A m x y tx ty} (ok : Tracks h s A m) (v : M)
    (ft : findTree x s.trees.forest = some tx) (fy : findTree y s.trees.forest = some ty)
    (rx : tx.root = x) (sep : x ∉ ty.vertices) :
    ∃ g B n, step h (.link x y v) = some (g, .done) ∧ Tracks g
      { s with
          trees := {s.trees.link x y with preferred := ((s.trees.access x).access y).preferred ++
              [(y, x)]}
          weight := Function.update s.weight x v } B n ∧
      g.work + 2 * balance n B ≤ h.work + 2 * balance m A + 21 + 94 * h.cells.size.log2 := by
  let f := s.trees
  let f₁ := f.access x
  let f₂ := f₁.access y
  let f' : State Nat := {f.link x y with preferred := f₂.preferred ++ [(y, x)]}
  obtain ⟨h₁, a, R, m₁, run₁, px, ok₁, b₁⟩ := tracked_access (tracks_same_cells (g :=
      h.tick) ok rfl) ft
  let A₁ : List Part := ⟨.node x a .nil, none⟩ :: R
  have fy' : findTree y f₁.forest = some ty := by simpa [f₁, f, State.access_forest] using fy
  obtain ⟨h₂, b, S, m₂, run₂, py, ok₂, b₂⟩ := tracked_access ok₁ fy'
  let T := BinaryTree.node y b .nil
  let Y : Part := ⟨T, none⟩
  let X : Part := ⟨solo x, none⟩
  let s₂ : Spec M := {s with trees := f₂}
  change Tracks h₂ s₂ (Y :: S) m₂ at ok₂
  have pathX : rootPath x tx = some [x] := by cases tx; simp [rootPath, ← rx]
  have pref₁ : f₁ = ⟨f.forest, f.preferred.filter (fun e => e.1 ∉ [x]) ++ pathEdges [x]⟩ :=
    State.access_eq_of_findTree_rootPath ft pathX
  have pref₂ := State.access_eq_of_findTree_rootPath (s := f₁) fy' py
  have rootX : (x, none) ∈ records f₂ := by
    apply record_none.mpr ⟨tx, ?_, rx⟩; simpa [f₂, f₁, f, State.access_forest] using
        (findTree_eq_some_spec ft).1
  have noOut (k : Nat) : (x, k) ∉ f₂.preferred := by
    intro e
    change (x, k) ∈ (f₁.access y).preferred at e; rw [pref₂] at e
    rcases List.mem_append.mp e with e | e
    · have mem := (List.mem_filter.mp e).1; rw [pref₁] at mem; simp [pathEdges] at mem
    · exact sep (mem_rootPath py (edge_start e))
  have member := singleton_part ok₂ rootX noOut
  have ne : x ≠ y := fun e => sep (e ▸ (findTree_eq_some_spec fy).2)
  have inS : X ∈ S := by
    rcases List.mem_cons.mp member with e | e
    · exact False.elim (ne (Option.some.inj (congrArg (fun p : Part => root p.tree) e)))
    · exact e
  obtain ⟨pre, post, eq⟩ := List.append_of_mem inS
  let R' := pre ++ post
  have perm : (Y :: S).Perm (rootsOf false x T ++ R') := by
    rw [eq]
    exact (List.Perm.cons Y List.perm_middle).trans (List.Perm.swap X Y R')
  have before := tracks_perm ok₂ perm
  have d : Delta f₂ f' x (some y) := delta_forest (link_delta ok.valid ft fy rx sep)
    (by simp [f₂, f₁, f, State.access_forest]) rfl
  have absent : (y, x) ∉ f₂.preferred := by
    intro e; have incoming := ok₂.valid.2.2.1 _ e
    have no := records_function ok₂.valid rootX (record_some.mpr incoming)
    cases no
  have np : f'.preferred.Nodup := by
    change (f₂.preferred ++ [(y, x)]).Nodup
    refine List.nodup_append.mpr ⟨ok₂.valid.2.1, by simp, ?_⟩
    intro e he z hz eq
    obtain rfl := List.mem_singleton.mp hz
    exact absent (eq ▸ he)
  have out := connected_rehang true v before (y := y) (z := y) rfl (by simp [T, keys]) d
    ((State.Valid.link (x := x) (y := y) ok.valid).1) np (by intro i j; simp [f', s₂]) (by simp)
  have cost := rehang_budget true v (y := y) (t := T) rfl before.inv
  refine ⟨_, _, m₂, by simp [step, run₁, run₂, rehang], out, ?_⟩
  have sz₁ : h₁.cells.size = h.cells.size := exposeLoop_size (h := h.tick) run₁
  have sz₂ : h₂.cells.size = h₁.cells.size := exposeLoop_size run₂
  have mono₁ := monotone_expose run₁
  have mono₂ := monotone_expose run₂
  change h.work + 1 ≤ h₁.work at mono₁
  change h₁.work + balance m₁ A₁ ≤ h.work + 1 + balance m A + 5 + 22 * h.cells.size.log2 at b₁
  change h₂.work + balance m₂ (Y :: S) ≤ h₁.work + balance m₁ A₁ + 5 + 22 * h₁.cells.size.log2 at b₂
  rw [sz₁, balance_perm perm] at b₂
  change _ + 2 * balance m₂ (rootsOf true x T ++ R') ≤ h₂.work + 2 * balance m₂ (rootsOf false x T
      ++ R') + _ at cost
  rw [sz₂, sz₁] at cost; omega

-- The uniform replay bound

private theorem tracked_step {h : Heap M} {s t A m a} (ok : Tracks h s A m) (op : Call M)
    (st : specStep s op = some (t, a)) : ∃ g B n, step h op = some (g, a) ∧ Tracks g t B n ∧
      g.work + 2 * balance n B ≤ h.work + 2 * balance m A + 100 * (1 + t.count.log2) := by
  cases op with
  | makeTree =>
    change some (growSpec s, Answer.vertex s.count) = some (t, a) at st
    cases st
    obtain ⟨e, tr, b⟩ := alloc_tracks ok
    exact ⟨_, _, _, e, tr, by rw [b]; omega⟩
  | access x =>
    cases ft : findTree x s.trees.forest with
    | none => simp [specStep, ft] at st
    | some tree =>
      obtain ⟨g, B, n, e, tr, b⟩ := query_access ok ft
      simp only [specStep, ft, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq] at st; obtain ⟨rfl, rfl⟩ := st
      rw [ok.size] at b; exact ⟨g, B, n, e, tr, by change _ ≤ _ + 100 * (1 + s.count.log2); omega⟩
  | findRoot x =>
    cases ft : findTree x s.trees.forest with
    | none => simp [specStep, ft] at st
    | some tree =>
      obtain ⟨g, B, n, e, tr, b⟩ := query_root ok ft
      simp only [specStep, ft, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq] at st; obtain ⟨rfl, rfl⟩ := st
      rw [ok.size] at b; exact ⟨g, B, n, e, tr, by change _ ≤ _ + 100 * (1 + s.count.log2); omega⟩
  | pathAggregate x =>
    cases ft : findTree x s.trees.forest with
    | none => simp [specStep, ft] at st
    | some tree =>
      cases hr : rootPath x tree with
      | none => simp [specStep, ft, hr] at st
      | some p =>
        obtain ⟨g, B, n, e, tr, b⟩ := query_aggregate ok ft hr
        simp only [specStep, ft, List.map_tail, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some, hr, Option.some.injEq, Prod.mk.injEq] at st; obtain ⟨rfl, rfl⟩ := st
        rw [ok.size] at b
        refine ⟨g, B, n, by simpa using e, tr, ?_⟩
        change _ ≤ _ + 100 * (1 + s.count.log2)
        omega
  | cut x =>
    cases ft : findTree x s.trees.forest with
    | none => simp [specStep, ft] at st
    | some tree =>
      by_cases eq : tree.root = x
      · simp only [specStep, ft, ne_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          eq, not_true_eq_false, guard_false] at st; cases st
      · obtain ⟨g, B, n, e, tr, b⟩ := cut_step ok ft eq
        simp only [specStep, ft, ne_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            eq, not_false_eq_true, guard_true, Option.some.injEq, Prod.mk.injEq] at st; obtain
            ⟨rfl, rfl⟩ := st
        rw [ok.size] at b; exact ⟨g, B, n, e, tr, by change _ ≤ _ + 100 * (1 + s.count.log2); omega⟩
  | link x y v =>
    cases ft : findTree x s.trees.forest with
    | none => simp [specStep, ft] at st
    | some tx =>
      cases fy : findTree y s.trees.forest with
      | none => simp [specStep, ft, fy] at st
      | some ty =>
        by_cases valid : tx.root = x ∧ x ∉ ty.vertices
        · obtain ⟨g, B, n, e, tr, b⟩ := link_step ok v ft fy valid.1 valid.2
          simp only [specStep, ft, fy, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
              valid, not_false_eq_true, and_true, guard_true, Option.some.injEq,
              Prod.mk.injEq] at st; obtain ⟨rfl, rfl⟩ := st
          rw [ok.size] at b
          refine ⟨g, B, n, e, tr, ?_⟩
          change _ ≤ _ + 100 * (1 + s.count.log2)
          omega
        · simp only [specStep, ft, fy, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            valid, guard_false] at st; cases st

private def Available (h : Heap M) (s : Spec M) (k : Nat) := ∃ A m, Tracks h s A m ∧ k =
    2 * balance m A

-- Take the least certified balance so the replay potential depends only on the two states,
-- not on the choice of component inventory witnessing their agreement.
private noncomputable def reserve (h : Heap M) (s : Spec M) : Nat := by
  classical exact if ex : ∃ k, Available h s k then Nat.find ex else 0

private theorem admits {h : Heap M} {s} (ex : ∃ k, Available h s k) : Available h s
    (reserve h s) := by
  classical simpa [reserve, ex] using Nat.find_spec ex

private theorem reserve_le {h : Heap M} {s A m} (ok : Tracks h s A m) : reserve h s ≤
    2 * balance m A := by
  classical
  have av : Available h s (2 * balance m A) := ⟨A, m, ok, rfl⟩
  have ex := Exists.intro _ av
  simpa [reserve, ex] using Nat.find_min' ex av

private theorem global_history (ops : List (Call M)) (s : Spec M) (answers : List (Answer M))
    (hs : replay specStep ({} : Spec M) ops = some (s, answers)) :
    ∃ h : Heap M, replay step {} ops = some (h, answers) ∧ Represents h s ∧
      h.work ≤ 100 * ops.length * (1 + s.count.log2) := by
  let valid := fun (h : Heap M) (s : Spec M) => ∃ k, Available h s k
  have ve : valid {} {} := ⟨0, [], _, tracks_empty, rfl⟩
  obtain ⟨_, g, run, hv, b⟩ := replay_budget 100 valid reserve (fun {h s t a} op hv st => by
    obtain ⟨A, m, tr, eq⟩ := admits hv
    obtain ⟨f, B, n, run, tr', cost⟩ := tracked_step tr op st
    have lim := reserve_le tr'
    exact ⟨f, run, ⟨_, B, n, tr', rfl⟩, by rw [eq]; omega⟩) ops ve hs
  have zero : reserve ({} : Heap M) {} = 0 := Nat.eq_zero_of_le_zero (reserve_le tracks_empty)
  rw [zero] at b
  obtain ⟨A, m, tr, _⟩ := admits hv
  exact ⟨g, run, tracks_rep tr, by change g.work + _ ≤ 0 + 0 + _ at b; omega⟩

end Cslib.Algorithms.Lean.LinkCutTree.SplayForest.Analysis

public section

namespace Cslib.Algorithms.Lean.LinkCutTree.SplayForest

/-- **Link-cut trees take logarithmic amortized time.** There is a uniform constant $C$ such
that every legal history of $m$ operations starting from the empty forest has a successful
pointer execution returning all of the specified answers and representing the specified final
forest. If $n$ vertices have been created, the execution costs at most
$C m (1 + \lfloor\log_2 n\rfloor)$ local work blocks (use $0$ for the logarithm of zero).
There is no deletion of vertices, so $n$ is the maximum population. Each allocation starts a
singleton and counts as an operation; there is no arbitrary initial tree or unpaid initial
potential. A handle, an aggregate and a monoid multiplication are unit-cost in this model.
The guarantee is on the total, not a worst-case bound for an individual operation. -/
theorem logarithmic_amortized_cost :
    ∃ C : Nat, ∀ {M : Type} [Monoid M] (ops : List (Call M)) (s : Spec M)
      (answers : List (Answer M)),
      replay specStep ({} : Spec M) ops = some (s, answers) →
      ∃ h : Heap M, replay step ({} : Heap M) ops = some (h, answers) ∧
        Represents h s ∧ h.work ≤ C * ops.length * (1 + s.count.log2) := by
  refine ⟨100, ?_⟩
  intro M inst ops s answers legal
  exact Analysis.global_history ops s answers legal

end Cslib.Algorithms.Lean.LinkCutTree.SplayForest
