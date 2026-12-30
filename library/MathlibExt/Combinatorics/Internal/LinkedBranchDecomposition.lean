/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel

/-!
# Linked branch-decompositions

A rooted binary tree whose leaves carry pairwise disjoint sets of at most one element splits a
finite set repeatedly in two. It is a branch-decomposition of width at most `w` for a function
`lam` on finite sets if `lam` is at most `w` on the part belonging to each subtree.

## Main definitions

* `MetaMathlibExt.BranchTree`: rooted binary trees with finite sets at their leaves.
* `MetaMathlibExt.BranchTree.IsBranchDecomposition`: branch-decompositions of width at most `w`.
* `MetaMathlibExt.BranchTree.IsConnectivity`: connectivity functions.

## Main results

* `MetaMathlibExt.BranchTree.IsBranchDecomposition.exists_linked`: for a connectivity function,
  a set with a branch-decomposition of width at most `w` has a linked one.

## References

* R. Thomas, *A Menger-like property of tree-width: the finite case*, J. Combin. Theory Ser. B 48
  (1990) 67–76 (not read; unverified).
* J. F. Geelen, A. M. H. Gerards, G. Whittle, *Branch-width and well-quasi-ordering in matroids and
  graphs*, J. Combin. Theory Ser. B 84 (2002) 270–290 (not read; unverified).
-/

public section

namespace MetaMathlibExt

open Relation

/-- A rooted binary tree whose leaves carry finite subsets of `Ω`. -/
inductive BranchTree (Ω : Type*) where
  /-- A single leaf carrying `A`. -/
  | leaf (A : Finset Ω) : BranchTree Ω
  /-- A root with subtrees `l` and `r`. -/
  | node (l r : BranchTree Ω) : BranchTree Ω

namespace BranchTree

variable {Ω : Type*}

/-- `IsChild s t` means that `s` is an immediate subtree of `t`. -/
inductive IsChild : BranchTree Ω → BranchTree Ω → Prop
  /-- The left subtree is a child. -/
  | left (l r : BranchTree Ω) : IsChild l (node l r)
  /-- The right subtree is a child. -/
  | right (l r : BranchTree Ω) : IsChild r (node l r)

variable [DecidableEq Ω]

/-- The ground set of a branch-tree is the union of the sets at its leaves. -/
@[expose] def ground : BranchTree Ω → Finset Ω
  | leaf A => A
  | node l r => l.ground ∪ r.ground

/- **Branch-decomposition of width at most `w`.** Let `lam` assign a natural number to every finite
subset of `Ω`. A branch-tree on `Ω` is a branch-decomposition of width at most `w` for `lam` if the
sets at its leaves are pairwise disjoint and have at most one element, and `lam` is at most `w` on
the ground set of every subtree. It decomposes its ground set. -/
/-- Leaves are disjoint sets of size at most one and each subtree has value at most `w`. -/
@[expose] def IsBranchDecomposition (lam : Finset Ω → ℕ) (w : ℕ) : BranchTree Ω → Prop
  | leaf A => A.card ≤ 1 ∧ lam A ≤ w
  | node l r => Disjoint l.ground r.ground ∧ lam (l.ground ∪ r.ground) ≤ w ∧
      l.IsBranchDecomposition lam w ∧ r.IsBranchDecomposition lam w

/- **Connectivity function.** A function `lam` from the finite subsets of `Ω` to the natural
numbers is a connectivity function if `lam ∅ = 0`, it is submodular,
`lam (A ∩ B) + lam (A ∪ B) ≤ lam A + lam B`, and it is posimodular,
`lam (A \ B) + lam (B \ A) ≤ lam A + lam B`, for all finite sets `A` and `B`. -/
/-- A connectivity function vanishes at `∅` and is submodular and posimodular. -/
structure IsConnectivity (lam : Finset Ω → ℕ) : Prop where
  /-- The empty set has value zero. -/
  empty : lam ∅ = 0
  /-- The sum of the values cannot increase on taking intersection and union. -/
  submodular (A B : Finset Ω) : lam (A ∩ B) + lam (A ∪ B) ≤ lam A + lam B
  /-- The sum of the values cannot increase on taking the two set differences. -/
  posimodular (A B : Finset Ω) : lam (A \ B) + lam (B \ A) ≤ lam A + lam B

variable {lam : Finset Ω → ℕ} {w : ℕ}

/-- The value of the ground set of a branch-decomposition is at most its width bound. -/
theorem IsBranchDecomposition.lam_le {t : BranchTree Ω} (h : t.IsBranchDecomposition lam w) :
    lam t.ground ≤ w := by
  cases t with
  | leaf A => exact h.2
  | node l r => exact h.2.1

/-- Every subtree is a branch-decomposition with the same width bound. -/
theorem IsBranchDecomposition.of_subtree {s t : BranchTree Ω} (h : t.IsBranchDecomposition lam w)
    (hs : ReflTransGen IsChild s t) : s.IsBranchDecomposition lam w := by
  induction hs with
  | refl => exact h
  | tail _ hc ih =>
    cases hc with
    | left l r => exact ih h.2.2.1
    | right l r => exact ih h.2.2.2

/-- The ground set of a subtree is contained in that of the tree. -/
theorem ground_subset_of_subtree {s t : BranchTree Ω} (hs : ReflTransGen IsChild s t) :
    s.ground ⊆ t.ground := by
  induction hs with
  | refl => exact subset_rfl
  | tail _ hc ih =>
    cases hc with
    | left l r => exact ih.trans Finset.subset_union_left
    | right l r => exact ih.trans Finset.subset_union_right

/-! ### Comparing costs -/

/-- `N` arises from `O` by exchanging elements for smaller ones and adding elements below `m`; if
`s` holds, then an element that is at least `m` was exchanged. -/
private def Red (m : ℕ) (s : Prop) (N O : Multiset ℕ) : Prop :=
  ∃ X Y Z, N = X + Y ∧ O = X + Z ∧ (∀ y ∈ Y, y < m ∨ ∃ z ∈ Z, y < z) ∧ (s → ∃ z ∈ Z, m ≤ z)

private theorem Red.mono {m : ℕ} {s s' : Prop} {N O : Multiset ℕ} (h : Red m s N O) (hs : s' → s) :
    Red m s' N O := by
  obtain ⟨X, Y, Z, h1, h2, h3, h4⟩ := h
  exact ⟨X, Y, Z, h1, h2, h3, h4 ∘ hs⟩

private theorem Red.add {m : ℕ} {s s' : Prop} {N O N' O' : Multiset ℕ} (h : Red m s N O)
    (h' : Red m s' N' O') : Red m (s ∨ s') (N + N') (O + O') := by
  obtain ⟨X, Y, Z, rfl, rfl, h, hs⟩ := h
  obtain ⟨X', Y', Z', rfl, rfl, h', hs'⟩ := h'
  refine ⟨X + X', Y + Y', Z + Z', add_add_add_comm .., add_add_add_comm .., fun y hy ↦ ?_, ?_⟩
  · simp only [Multiset.mem_add] at hy ⊢
    grind
  · simp only [Multiset.mem_add]
    grind

private theorem Red.isDershowitzMannaLT {m : ℕ} {N O : Multiset ℕ} (h : Red m True N O) :
    N.IsDershowitzMannaLT O := by
  obtain ⟨X, Y, Z, rfl, rfl, h, hs⟩ := h
  obtain ⟨z, hz, hm⟩ := hs trivial
  exact ⟨X, Y, Z, fun hZ ↦ by simp [hZ] at hz, rfl, rfl, fun y hy ↦
    (h y hy).elim (fun hy ↦ ⟨z, hz, hy.trans_le hm⟩) id⟩

/-- The value `x` may be exchanged for `y` and `z`: either one of them is `x` and the other is less
than `m`, or both are less than `x` or `m`. -/
private def Good (m x y z : ℕ) : Prop :=
  (y = x ∧ z < m) ∨ (z = x ∧ y < m) ∨ ((y < m ∨ y < x) ∧ (z < m ∨ z < x))

private theorem Good.min {m x y z x' y' z' : ℕ} (h : Good m x y z) (h' : Good m x' y' z') :
    Good m (min x x') (min y y') (min z z') := by
  unfold Good at *
  omega

private theorem Good.red {m x y z : ℕ} (h : Good m x y z) :
    Red m (m ≤ x ∧ (y < m ∨ y < x) ∧ (z < m ∨ z < x)) ({y} + {z}) {x} := by
  by_cases h' : (y < m ∨ y < x) ∧ (z < m ∨ z < x)
  · exact ⟨0, {y} + {z}, {x}, by simp, by simp, by simpa using h', by simp +contextual⟩
  · rcases h.imp_right (·.resolve_right h') with ⟨rfl, hz⟩ | ⟨rfl, hy⟩
    · exact ⟨{y}, {z}, 0, rfl, by simp, by simpa using hz, fun h ↦ absurd h.2 h'⟩
    · exact ⟨{z}, {y}, 0, add_comm .., by simp, by simpa using hy, fun h ↦ absurd h.2 h'⟩

/-- The values of `lam` at the nodes, together with the smaller of the two values at the ends of
each edge. -/
private def cost (lam : Finset Ω → ℕ) : BranchTree Ω → Multiset ℕ
  | leaf A => {lam A}
  | node l r => {lam (l.ground ∪ r.ground)} +
      ({min (lam (l.ground ∪ r.ground)) (lam l.ground)} + l.cost lam) +
      ({min (lam (l.ground ∪ r.ground)) (lam r.ground)} + r.cost lam)

private theorem cost_comm (lam : Finset Ω → ℕ) (l r : BranchTree Ω) :
    (node l r).cost lam = (node r l).cost lam := by
  simp only [cost, Finset.union_comm l.ground]
  exact add_right_comm ..

/-- Replace the set at each leaf by its image under `f`. -/
private def mapLeaves (f : Finset Ω → Finset Ω) : BranchTree Ω → BranchTree Ω
  | leaf A => leaf (f A)
  | node l r => node (l.mapLeaves f) (r.mapLeaves f)

private theorem ground_mapLeaves {f : Finset Ω → Finset Ω} (hf : ∀ X Y, f (X ∪ Y) = f X ∪ f Y)
    (t : BranchTree Ω) : (t.mapLeaves f).ground = f t.ground := by
  induction t with
  | leaf X => rfl
  | node l r hl hr => simp only [mapLeaves, ground, hl, hr, hf]

private theorem ground_inter (A : Finset Ω) (t : BranchTree Ω) :
    (t.mapLeaves (· ∩ A)).ground = t.ground ∩ A :=
  ground_mapLeaves (fun _ _ ↦ Finset.union_inter_distrib_right ..) t

private theorem ground_sdiff (A : Finset Ω) (t : BranchTree Ω) :
    (t.mapLeaves (· \ A)).ground = t.ground \ A :=
  ground_mapLeaves (fun _ _ ↦ Finset.union_sdiff_distrib ..) t

private theorem inter_of_subset {A : Finset Ω} {t : BranchTree Ω} (h : t.ground ⊆ A) :
    t.mapLeaves (· ∩ A) = t := by
  induction t with
  | leaf X => exact congrArg leaf (Finset.inter_eq_left.mpr h)
  | node l r hl hr =>
    rw [mapLeaves, hl (Finset.subset_union_left.trans h), hr (Finset.subset_union_right.trans h)]

variable {m : ℕ} {A : Finset Ω}

private theorem isBranchDecomposition_mapLeaves {f : Finset Ω → Finset Ω}
    (hf : ∀ X Y, f (X ∪ Y) = f X ∪ f Y) (hf' : ∀ X, f X ⊆ X) {t : BranchTree Ω}
    (h : ∀ x, ReflTransGen IsChild x t → lam (f x.ground) ≤ w)
    (ht : t.IsBranchDecomposition lam w) : (t.mapLeaves f).IsBranchDecomposition lam w := by
  induction t with
  | leaf X => exact ⟨(Finset.card_le_card (hf' X)).trans ht.1, h _ .refl⟩
  | node l r hl hr =>
    refine ⟨?_, ?_, hl (fun x hx ↦ h x (hx.tail (.left l r))) ht.2.2.1,
      hr (fun x hx ↦ h x (hx.tail (.right l r))) ht.2.2.2⟩ <;>
      rw [ground_mapLeaves hf, ground_mapLeaves hf]
    · exact ht.1.mono (hf' _) (hf' _)
    · rw [← hf]
      exact h _ .refl

private theorem red_sdiff_inter {t : BranchTree Ω}
    (h : ∀ x, ReflTransGen IsChild x t →
      Good m (lam x.ground) (lam (x.ground \ A)) (lam (x.ground ∩ A))) :
    Red m False ((t.mapLeaves (· \ A)).cost lam + (t.mapLeaves (· ∩ A)).cost lam)
      (t.cost lam) := by
  induction t with
  | leaf X => exact (h _ .refl).red.mono False.elim
  | node l r hl hr =>
    have hg := h _ .refl
    have hgl := h l (.single (.left l r))
    have hgr := h r (.single (.right l r))
    have hl' := hl fun x hx ↦ h x (hx.tail (.left l r))
    have hr' := hr fun x hx ↦ h x (hx.tail (.right l r))
    simp only [ground, Finset.union_sdiff_distrib, Finset.union_inter_distrib_right] at hg
    have := ((hg.red.add ((hg.min hgl).red.add hl')).add ((hg.min hgr).red.add hr')).mono
      False.elim
    simp only [mapLeaves, cost, ground_sdiff, ground_inter]
    convert this using 1
    abel

/-- The subtree `e` can be exchanged along `A`: some tree `e'` with ground set `e.ground ∪ A`
contains the tree `s` and, without `s` but together with the part of `e` inside `A`, costs at most
as much as `e`. It costs less unless `lam` is less than `m` on `e.ground ∪ A` and takes the same
value on `e.ground ∩ A` and `e.ground`. -/
private def Exchanged (lam : Finset Ω → ℕ) (w m : ℕ) (A : Finset Ω) (s e : BranchTree Ω) : Prop :=
  ∃ (e' : BranchTree Ω) (M : Multiset ℕ),
    e'.IsBranchDecomposition lam w ∧ e'.ground = e.ground ∪ A ∧ e'.cost lam = M + s.cost lam ∧
    Red m (¬(lam (e.ground ∪ A) < m ∧ lam (e.ground ∩ A) = lam e.ground))
      (M + (e.mapLeaves (· ∩ A)).cost lam) (e.cost lam)

private theorem Exchanged.swap {s l r : BranchTree Ω} (h : Exchanged lam w m A s (node l r)) :
    Exchanged lam w m A s (node r l) := by
  have hg : (BranchTree.node r l).ground = (BranchTree.node l r).ground := Finset.union_comm ..
  unfold Exchanged at *
  rw [hg, cost_comm lam r l, mapLeaves, cost_comm]
  exact h

/-- One step of the exchange along a chain of subtrees: `b` is exchanged, and the other child `r`
splits into its part outside `A` and its part inside `A`. -/
private theorem Exchanged.node {s b r : BranchTree Ω} (hmw : m ≤ w)
    (h : Exchanged lam w m A s b) (hd : Disjoint b.ground r.ground)
    (hw : lam (b.ground ∪ r.ground) ≤ w) (hrb : r.IsBranchDecomposition lam w)
    (hgood : Good m (lam (b.ground ∪ r.ground)) (lam (b.ground ∪ r.ground ∪ A))
      (lam ((b.ground ∪ r.ground) ∩ A)))
    (hgoodb : Good m (lam b.ground) (lam (b.ground ∪ A)) (lam (b.ground ∩ A)))
    (hr : ∀ x, ReflTransGen IsChild x r →
      Good m (lam x.ground) (lam (x.ground \ A)) (lam (x.ground ∩ A)))
    (hmb : m ≤ lam b.ground) (hm : m ≤ lam (b.ground ∪ r.ground)) :
    Exchanged lam w m A s (node b r) := by
  obtain ⟨b', M, hbb', hb', hcost, hred⟩ := h
  have hU : b.ground ∪ A ∪ r.ground \ A = b.ground ∪ r.ground ∪ A := by
    rw [Finset.union_assoc, Finset.union_sdiff_self_eq_union, Finset.union_comm A,
      ← Finset.union_assoc]
  have hI : b.ground ∩ A ∪ r.ground ∩ A = (b.ground ∪ r.ground) ∩ A :=
    (Finset.union_inter_distrib_right ..).symm
  refine ⟨BranchTree.node b' (r.mapLeaves (· \ A)), {lam (b.ground ∪ r.ground ∪ A)} +
      ({min (lam (b.ground ∪ r.ground ∪ A)) (lam (b.ground ∪ A))} + M) +
      ({min (lam (b.ground ∪ r.ground ∪ A)) (lam (r.ground \ A))} +
        (r.mapLeaves (· \ A)).cost lam),
    ⟨?_, ?_, hbb', isBranchDecomposition_mapLeaves (fun _ _ ↦ Finset.union_sdiff_distrib ..)
      (fun _ ↦ Finset.sdiff_subset) (fun x hx ↦ ?_) hrb⟩, ?_, ?_, ?_⟩
  · rw [hb', ground_sdiff]
    exact Finset.disjoint_union_left.mpr
      ⟨hd.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  · rw [hb', ground_sdiff, hU]
    unfold Good at hgood
    omega
  · have := hr x hx
    have := (hrb.of_subtree hx).lam_le
    unfold Good at *
    omega
  · rw [ground, hb', ground_sdiff, hU, ground]
  · simp only [cost, ground_sdiff, hb', hU, hcost]
    abel
  · have := ((hgood.red.add ((hgood.min hgoodb).red.add hred)).add
      ((hgood.min (hr r .refl)).red.add (red_sdiff_inter hr))).mono (s' :=
        ¬(lam (b.ground ∪ r.ground ∪ A) < m ∧
          lam ((b.ground ∪ r.ground) ∩ A) = lam (b.ground ∪ r.ground)))
      (by unfold Good at hgood; omega)
    simp only [ground, cost, mapLeaves, ground_inter, hI]
    convert this using 1
    abel

/-- The exchange along a chain of subtrees from `D` up to `e`: a tree `s` with ground set `A`
takes the place of `D`, and the subtrees leaving the chain lose their elements in `A`. -/
private theorem exchanged_of_chain {C D s : BranchTree Ω} (hmw : m ≤ w)
    (hs : s.IsBranchDecomposition lam w) (hsA : s.ground = A) (hDA : D.ground ⊆ A) (hA : lam A < m)
    (hon : ∀ x, D.ground ⊆ x.ground → ReflTransGen IsChild x C →
      Good m (lam x.ground) (lam (x.ground ∪ A)) (lam (x.ground ∩ A)))
    (hoff : ∀ x, Disjoint D.ground x.ground → ReflTransGen IsChild x C →
      Good m (lam x.ground) (lam (x.ground \ A)) (lam (x.ground ∩ A)))
    {e : BranchTree Ω} (h : ReflTransGen (fun c d ↦ IsChild c d ∧ m ≤ lam c.ground) D e)
    (heC : ReflTransGen IsChild e C) (he : e.IsBranchDecomposition lam w) (hme : m ≤ lam e.ground) :
    D.ground ⊆ e.ground ∧ Exchanged lam w m A s e := by
  induction h with
  | refl =>
    refine ⟨subset_rfl, s, 0, hs, by rw [hsA, Finset.union_eq_right.mpr hDA], by simp, ?_⟩
    rw [zero_add, inter_of_subset hDA, Finset.union_eq_right.mpr hDA, Finset.inter_eq_left.mpr hDA]
    exact ⟨D.cost lam, 0, 0, by simp, by simp, by simp, fun h ↦ absurd ⟨hA, rfl⟩ h⟩
  | tail hchain hc ih =>
    obtain ⟨hc, hmb⟩ := hc
    cases hc with
    | left b r =>
      have hbC : ReflTransGen IsChild _ C := .head (.left _ r) heC
      obtain ⟨hDb, hb⟩ := ih hbC he.2.2.1 hmb
      have hDc := hDb.trans (Finset.subset_union_left (s₂ := r.ground))
      exact ⟨hDc, hb.node hmw he.1 he.2.1 he.2.2.2 (hon (.node _ r) hDc heC) (hon _ hDb hbC)
        (fun x hx ↦ hoff x (he.1.mono hDb (ground_subset_of_subtree hx))
          (hx.trans (.head (.right _ r) heC))) hmb hme⟩
    | right r b =>
      have hbC : ReflTransGen IsChild _ C := .head (.right r _) heC
      obtain ⟨hDb, hb⟩ := ih hbC he.2.2.2 hmb
      have hDc := hDb.trans (Finset.subset_union_right (s₁ := r.ground))
      have hgood := hon (.node r _) hDc heC
      have hw := he.2.1
      rw [ground, Finset.union_comm] at hgood hme
      rw [Finset.union_comm] at hw
      exact ⟨hDc, (hb.node hmw he.1.symm hw he.2.2.1 hgood (hon _ hDb hbC)
        (fun x hx ↦ hoff x (he.1.symm.mono hDb (ground_subset_of_subtree hx))
          (hx.trans (.head (.left r _) heC))) hmb hme).swap⟩

/-! ### Choosing the exchange -/

/-- The ground sets of all subtrees. -/
private def parts : BranchTree Ω → Finset (Finset Ω)
  | leaf A => {A}
  | node l r => insert (l.ground ∪ r.ground) (l.parts ∪ r.parts)

private theorem ground_mem_parts (t : BranchTree Ω) : t.ground ∈ t.parts := by
  cases t <;> simp [ground, parts]

private theorem mem_parts_of_subtree {s t : BranchTree Ω} (h : ReflTransGen IsChild s t) :
    s.ground ∈ t.parts := by
  induction h with
  | refl => exact ground_mem_parts s
  | tail _ hc ih =>
    cases hc with
    | left l r => exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ih)
    | right l r => exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ih)

private theorem subset_ground_of_mem_parts {t : BranchTree Ω} {U : Finset Ω} (h : U ∈ t.parts) :
    U ⊆ t.ground := by
  induction t with
  | leaf A => exact (Finset.mem_singleton.mp h).subset
  | node l r hl hr =>
    rcases Finset.mem_insert.mp h with rfl | h
    · exact subset_rfl
    · rcases Finset.mem_union.mp h with h | h
      exacts [(hl h).trans Finset.subset_union_left, (hr h).trans Finset.subset_union_right]

/-- The ground sets of the subtrees form a laminar family. -/
private theorem laminar {t : BranchTree Ω} (ht : t.IsBranchDecomposition lam w) {U U' : Finset Ω}
    (hU : U ∈ t.parts) (hU' : U' ∈ t.parts) : U ⊆ U' ∨ U' ⊆ U ∨ Disjoint U U' := by
  induction t with
  | leaf A =>
    exact .inl ((Finset.mem_singleton.mp hU).trans (Finset.mem_singleton.mp hU').symm).subset
  | node l r hl hr =>
    rcases Finset.mem_insert.mp hU with rfl | h
    · exact .inr (.inl (subset_ground_of_mem_parts hU'))
    rcases Finset.mem_insert.mp hU' with rfl | h'
    · exact .inl (subset_ground_of_mem_parts hU)
    rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_union.mp h' with h' | h'
    · exact hl ht.2.2.1 h h'
    · exact .inr (.inr (ht.1.mono (subset_ground_of_mem_parts h) (subset_ground_of_mem_parts h')))
    · exact .inr (.inr (ht.1.symm.mono (subset_ground_of_mem_parts h)
        (subset_ground_of_mem_parts h')))
    · exact hr ht.2.2.2 h h'

/-- The parts of `t` that meet `A` without being contained in it. -/
private def crossing (t : BranchTree Ω) (A : Finset Ω) : Finset (Finset Ω) :=
  {U ∈ t.parts | ¬U ⊆ A ∧ ¬Disjoint U A}

private theorem card_crossing_sdiff_lt {t : BranchTree Ω} (ht : t.IsBranchDecomposition lam w)
    {U : Finset Ω} (hU : U ∈ t.crossing A) : (t.crossing (A \ U)).card < (t.crossing A).card := by
  obtain ⟨hUt, hUA, hdis⟩ := Finset.mem_filter.mp hU
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun X hX ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨hXt, hXA, hXd⟩ := Finset.mem_filter.mp hX
    refine Finset.mem_filter.mpr ⟨hXt, fun hXA' ↦ ?_,
      fun hd ↦ hXd (hd.mono_right Finset.sdiff_subset)⟩
    rcases laminar ht hXt hUt with h | h | h
    · exact hXd (Finset.disjoint_sdiff.mono_left h)
    · exact hUA (h.trans hXA')
    · exact hXA (Finset.subset_sdiff.mpr ⟨hXA', h⟩)
  · rw [← h] at hU
    exact (Finset.mem_filter.mp hU).2.2 Finset.disjoint_sdiff

private theorem card_crossing_union_lt {t : BranchTree Ω} (ht : t.IsBranchDecomposition lam w)
    {U : Finset Ω} (hU : U ∈ t.crossing A) : (t.crossing (A ∪ U)).card < (t.crossing A).card := by
  obtain ⟨hUt, hUA, hdis⟩ := Finset.mem_filter.mp hU
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun X hX ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨hXt, hXA, hXd⟩ := Finset.mem_filter.mp hX
    refine Finset.mem_filter.mpr ⟨hXt, fun h ↦ hXA (h.trans Finset.subset_union_left),
      fun hd ↦ ?_⟩
    rcases laminar ht hXt hUt with h | h | h
    · exact hXA (h.trans Finset.subset_union_right)
    · exact hdis (hd.mono_left h)
    · exact hXd (Finset.disjoint_union_right.mpr ⟨hd, h⟩)
  · rw [← h] at hU
    exact (Finset.mem_filter.mp hU).2.1 Finset.subset_union_right

/-- If a set of value less than `m` separates the ends of a chain of subtrees of value at least
`m`, the upper end can be replaced by a cheaper tree with the same ground set. -/
private theorem exists_cost_lt (hlam : IsConnectivity lam) {C D : BranchTree Ω}
    (hC : C.IsBranchDecomposition lam w) (hm : m ≤ lam C.ground)
    (h : ReflTransGen (fun c d ↦ IsChild c d ∧ m ≤ lam c.ground) D C)
    (hA₀ : ∃ A, D.ground ⊆ A ∧ A ⊆ C.ground ∧ lam A < m) :
    ∃ C' : BranchTree Ω, C'.IsBranchDecomposition lam w ∧ C'.ground = C.ground ∧
      (C'.cost lam).IsDershowitzMannaLT (C.cost lam) := by
  -- Among the separating sets of least value, choose one crossed by the fewest parts of `C`.
  obtain ⟨A, ⟨hDA, hAC⟩, hmin⟩ : ∃ A, (D.ground ⊆ A ∧ A ⊆ C.ground) ∧
      ∀ B, D.ground ⊆ B → B ⊆ C.ground →
        lam A ≤ lam B ∧ (lam B = lam A → (C.crossing A).card ≤ (C.crossing B).card) := by
    obtain ⟨A₀, hA₀⟩ := hA₀
    let S : Set (Finset Ω) := {A | D.ground ⊆ A ∧ A ⊆ C.ground}
    have hne : S.Nonempty := ⟨A₀, hA₀.1, hA₀.2.1⟩
    let f : Finset Ω → ℕ ×ₗ ℕ := fun A ↦ toLex (lam A, (C.crossing A).card)
    refine ⟨Function.argminOn f S hne, Function.argminOn_mem f S hne, fun B hB hB' ↦ ?_⟩
    have := Prod.Lex.le_iff.mp (Function.argminOn_le f S (show B ∈ S from ⟨hB, hB'⟩))
    simp only [f, ofLex_toLex] at this ⊢
    omega
  have hA : lam A < m := by
    obtain ⟨A₀, h1, h2, h3⟩ := hA₀
    exact (hmin A₀ h1 h2).1.trans_lt h3
  have hon : ∀ x : BranchTree Ω, D.ground ⊆ x.ground → ReflTransGen IsChild x C →
      Good m (lam x.ground) (lam (x.ground ∪ A)) (lam (x.ground ∩ A)) := fun x hDx hx ↦ by
    have h1 := hlam.submodular x.ground A
    have h2 := (hmin _ (Finset.subset_inter hDx hDA)
      (Finset.inter_subset_right.trans hAC)).1
    have h3 := (hmin _ (hDx.trans Finset.subset_union_left)
      (Finset.union_subset (ground_subset_of_subtree hx) hAC)).1
    unfold Good
    omega
  have hoff : ∀ x : BranchTree Ω, Disjoint D.ground x.ground → ReflTransGen IsChild x C →
      Good m (lam x.ground) (lam (x.ground \ A)) (lam (x.ground ∩ A)) := fun x hDx hx ↦ by
    by_cases hxA : x.ground ⊆ A
    · rw [Finset.sdiff_eq_empty_iff_subset.mpr hxA, Finset.inter_eq_left.mpr hxA, hlam.empty]
      exact .inr (.inl ⟨rfl, by omega⟩)
    by_cases hdis : Disjoint x.ground A
    · rw [Finset.sdiff_eq_self_of_disjoint hdis, Finset.disjoint_iff_inter_eq_empty.mp hdis,
        hlam.empty]
      exact .inl ⟨rfl, by omega⟩
    have hcr : x.ground ∈ C.crossing A :=
      Finset.mem_filter.mpr ⟨mem_parts_of_subtree hx, hxA, hdis⟩
    have h1 := hlam.submodular x.ground A
    have h2 := hlam.posimodular x.ground A
    have h3 := hmin (A \ x.ground) (Finset.subset_sdiff.mpr ⟨hDA, hDx⟩)
      (Finset.sdiff_subset.trans hAC)
    have h4 := hmin (A ∪ x.ground) (hDA.trans Finset.subset_union_left)
      (Finset.union_subset hAC (ground_subset_of_subtree hx))
    have h5 := card_crossing_sdiff_lt hC hcr
    have h6 := card_crossing_union_lt hC hcr
    rw [Finset.union_comm] at h1
    unfold Good
    omega
  have hmw : m ≤ w := hm.trans hC.lam_le
  have hsub : ∀ {e}, ReflTransGen (fun c d ↦ IsChild c d ∧ m ≤ lam c.ground) D e →
      ReflTransGen IsChild D e := fun h ↦ ReflTransGen.mono (fun _ _ h ↦ h.1) _ _ h
  have hs : (C.mapLeaves (· ∩ A)).IsBranchDecomposition lam w := by
    refine isBranchDecomposition_mapLeaves (fun _ _ ↦ Finset.union_inter_distrib_right ..)
      (fun _ ↦ Finset.inter_subset_left) (fun x hx ↦ ?_) hC
    have hle := (hC.of_subtree hx).lam_le
    rcases laminar hC (mem_parts_of_subtree (hsub h)) (mem_parts_of_subtree hx) with h | h | h
    · have := hon x h hx
      unfold Good at this
      omega
    · rwa [Finset.inter_eq_left.mpr (h.trans hDA)]
    · have := hoff x h hx
      unfold Good at this
      omega
  have hsA : (C.mapLeaves (· ∩ A)).ground = A := by
    rw [ground_inter, Finset.inter_eq_right.mpr hAC]
  obtain ⟨-, C', M, hC', hg, hcost, hred⟩ :=
    exchanged_of_chain hmw hs hsA hDA hA hon hoff h .refl hC hm
  rw [Finset.union_eq_left.mpr hAC] at hg hred
  refine ⟨C', hC', hg, ?_⟩
  rw [hcost]
  exact (hred.mono fun _ h ↦ h.1.not_ge hm).isDershowitzMannaLT

private theorem cost_node_lt {l l' : BranchTree Ω} (r : BranchTree Ω) (hg : l'.ground = l.ground)
    (h : (l'.cost lam).IsDershowitzMannaLT (l.cost lam)) :
    ((node l' r).cost lam).IsDershowitzMannaLT ((node l r).cost lam) := by
  obtain ⟨X, Y, Z, hZ, h1, h2, h⟩ := h
  refine ⟨{lam (l.ground ∪ r.ground)} + {min (lam (l.ground ∪ r.ground)) (lam l.ground)} + X +
    ({min (lam (l.ground ∪ r.ground)) (lam r.ground)} + r.cost lam), Y, Z, hZ, ?_, ?_, h⟩
  · rw [cost, hg, h1]
    abel
  · rw [cost, h2]
    abel

/-- Replacing a subtree by a cheaper one with the same ground set gives a cheaper tree. -/
private theorem exists_cost_lt_of_subtree {s s' t : BranchTree Ω} (h : ReflTransGen IsChild s t)
    (ht : t.IsBranchDecomposition lam w) (hs' : s'.IsBranchDecomposition lam w)
    (hg : s'.ground = s.ground) (hlt : (s'.cost lam).IsDershowitzMannaLT (s.cost lam)) :
    ∃ t' : BranchTree Ω, t'.IsBranchDecomposition lam w ∧ t'.ground = t.ground ∧
      (t'.cost lam).IsDershowitzMannaLT (t.cost lam) := by
  induction h with
  | refl => exact ⟨s', hs', hg, hlt⟩
  | tail _ hc ih =>
    cases hc with
    | left _ r =>
      obtain ⟨l', hl', hg', hlt'⟩ := ih ht.2.2.1
      refine ⟨node l' r, ?_, by rw [ground, ground, hg'], cost_node_lt r hg' hlt'⟩
      simpa only [IsBranchDecomposition, hg'] using ⟨ht.1, ht.2.1, hl', ht.2.2.2⟩
    | right l _ =>
      obtain ⟨r', hr', hg', hlt'⟩ := ih ht.2.2.2
      refine ⟨node l r', ?_, by rw [ground, ground, hg'], ?_⟩
      · simpa only [IsBranchDecomposition, hg'] using ⟨ht.1, ht.2.1, ht.2.2.1, hr'⟩
      · rw [cost_comm lam l, cost_comm lam l]
        exact cost_node_lt l hg' hlt'

/- **Linked branch-decompositions.** Let `lam` be a connectivity function on the finite subsets of
`Ω`, and let a finite set have a branch-decomposition `t₀` of width at most `w` for `lam`. Then the
same set has a branch-decomposition `t` of width at most `w` that is linked: if `e` is a subtree of
`t`, and `f` is reached from `e` by repeatedly passing to one of the two subtrees at the root, and
`lam` is at least `m` on the ground sets of `e`, of `f` and of all trees passed on the way, then
`lam` is at least `m` on every set `A` with `f.ground ⊆ A ⊆ e.ground`. -/
/-- For a connectivity function one can make a decomposition linked at the same width bound. -/
theorem IsBranchDecomposition.exists_linked (hlam : IsConnectivity lam) {t₀ : BranchTree Ω}
    (h₀ : t₀.IsBranchDecomposition lam w) :
    ∃ t : BranchTree Ω, t.IsBranchDecomposition lam w ∧ t.ground = t₀.ground ∧
      ∀ (m : ℕ) (e f : BranchTree Ω), ReflTransGen IsChild e t → m ≤ lam e.ground →
        ReflTransGen (fun c d ↦ IsChild c d ∧ m ≤ lam c.ground) f e →
          ∀ A, f.ground ⊆ A → A ⊆ e.ground → m ≤ lam A := by
  have hwf : WellFounded fun s t : BranchTree Ω ↦
      (s.cost lam).IsDershowitzMannaLT (t.cost lam) :=
    InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT
  obtain ⟨t, ⟨ht, hg⟩, hmin⟩ := hwf.has_min
    {t : BranchTree Ω | t.IsBranchDecomposition lam w ∧ t.ground = t₀.ground} ⟨t₀, h₀, rfl⟩
  refine ⟨t, ht, hg, fun m e f he hm hchain A hfA hAe ↦ ?_⟩
  by_contra! hA
  obtain ⟨e', he', hge, hlt⟩ :=
    exists_cost_lt hlam (ht.of_subtree he) hm hchain ⟨A, hfA, hAe, hA⟩
  obtain ⟨t', ht', hgt, hlt'⟩ := exists_cost_lt_of_subtree he ht he' hge hlt
  exact hmin t' ⟨ht', hgt.trans hg⟩ hlt'

end BranchTree

end MetaMathlibExt
