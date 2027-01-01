/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Region
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Euler's inequality for one side of a circuit

Label each interior edge independently by a bit. Triangle parities determine these bits
up to vertex labels, and one parity is redundant because the sum of all triangle counts
of marked edges is even. Boundary vertices share a label, which can be fixed in advance.
This bounds the number of edge bits by the number of interior vertices plus the number
of triangles minus one. It avoids constructing a spanning tree after cutting the map.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces.Region

open Finset

variable {V : Type*} [LinearOrder V] [Fintype V] {F : V → V → V → Prop} {q : V → V → Prop}
  {x y z : V}

/-- The boundary has a dart, and any vertex predicate constant along all boundary darts
has one value at their tails. -/
def OneBoundary (F : V → V → V → Prop) (q : V → V → Prop) : Prop :=
  (∃ x y, Border F q x y) ∧ ∀ p : V → Prop, (∀ i j, Border F q i j → (p i ↔ p j)) →
    ∀ i j k l, Border F q i j → Border F q k l → (p i ↔ p k)

private def mark (u : ↥(edges F q) → Prop) (x y : V) : Prop :=
  if h : (x, y) ∈ edges F q then u ⟨(x, y), h⟩
  else if h : (y, x) ∈ edges F q then u ⟨(y, x), h⟩ else True

private def parity (l : V → V → Prop) (x y z : V) := l x y ↔ (l y z ↔ l z x)

private theorem symm (u : ↥(edges F q) → Prop) (x y : V) : mark u x y ↔ mark u y x := by
  classical
  have ne : (x, y) ∈ edges F q → (y, x) ∉ edges F q := fun h k =>
    (mem_filter.mp h).2.2.not_gt (mem_filter.mp k).2.2
  unfold mark
  split_ifs <;> first | rfl | grind

private theorem off (u : ↥(edges F q) → Prop) (n : ¬ q x y) : mark u x y := by
  classical
  have a : (x, y) ∉ edges F q := fun h => n (mem_filter.mp (mem_filter.mp h).1).2.2
  have b : (y, x) ∉ edges F q := fun h => n (mem_filter.mp h).2.1
  simp [mark, a, b]

variable (R : Region F q)
include R

omit [LinearOrder V] in
/-- A dart of the region whose tail is not interior starts at least one boundary dart. -/
theorem boundary_or_inside (e : Edge F x y) (h : q x y) (n : x ∉ inside F q) :
    ∃ i, Border F q x i := by
  classical
  by_contra bad
  apply n
  refine mem_filter.mpr ⟨mem_univ _, ⟨y, e⟩, fun i ei => ?_⟩
  refine R.toSphere.back (P := q x) ei e h fun j k f _ hk => ?_
  have ky : q k x := by
    by_contra hn
    exact bad ⟨k, R.rev ⟨j, R.rot (R.rot f)⟩, hk, hn⟩
  exact (R.turn f).mpr ((R.turn (R.rot f)).mpr ky)

private theorem missing {a : V × V × V} (ha : a ∈ faces F q) {l : V → V → Prop}
    (s : ∀ i j, l i j ↔ l j i) (outside : ∀ i j, ¬q i j → l i j)
    (h : ∀ t ∈ (faces F q).erase a, parity l t.1 t.2.1 t.2.2) : Flat F l := by
  classical
  let bit (i j : V) : ℤ := if l i j then 0 else 1
  let val (t : V × V × V) := bit t.1 t.2.1 + bit t.2.1 t.2.2 + bit t.2.2 t.1
  have test (t : V × V × V) : parity l t.1 t.2.1 t.2.2 ↔ 2 ∣ val t := by
    unfold val bit parity
    split_ifs <;> simp_all only [iff_true, iff_false, false_iff, true_iff,
      not_true_eq_false] <;> omega
  have even : 2 ∣ ∑ t ∈ faces F q, val t := by
    have eq := (R.sum_faces (fun i j _ => bit i j)).symm.trans
      ((R.sum_darts bit).trans (R.sum_edges bit))
    refine eq.symm ▸ dvd_add (dvd_sum fun t _ => ?_) (dvd_sum fun t ht => ?_)
    · have hv : bit t.1 t.2 = bit t.2 t.1 := by unfold bit; rw [s t.1 t.2]
      rw [hv]; omega
    · have n : ¬q t.2 t.1 := (mem_filter.mp ht).2.2.2
      have u := (s t.1 t.2).mpr (outside _ _ n)
      simp [bit, u]
  have other : 2 ∣ ∑ t ∈ (faces F q).erase a, val t :=
    dvd_sum fun t ht => (test t).mp (h t ht)
  have all (t : V × V × V) (ht : t ∈ faces F q) : parity l t.1 t.2.1 t.2.2 := by
    by_cases e : t = a
    · subst t
      rw [← add_sum_erase _ _ ha] at even
      exact (test a).mpr (by omega)
    · exact h t (mem_erase.mpr ⟨e, ht⟩)
  refine ⟨fun i j _ => s i j, ?_⟩
  intro i j k f
  have eq := R.turn f
  have eq' := R.turn (R.rot f)
  by_cases u : q i j
  · have aux {x y z : V} (g : F x y z) (t : q x y) (xy : x < y) (xz : x < z) :
        parity l x y z := all (x, y, z)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, g, t⟩, xy, xz⟩)
    have v := eq.mp u
    have w := eq'.mp v
    have min : (i < j ∧ i < k) ∨ (j < k ∧ j < i) ∨ (k < i ∧ k < j) := by
      have := R.ne f
      have := R.ne (R.rot f)
      have := R.ne (R.rot (R.rot f))
      grind
    rcases min with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact aux f u h₁ h₂
    · have g := aux (R.rot f) v h₁ h₂
      unfold parity at g
      grind
    · have g := aux (R.rot (R.rot f)) w h₁ h₂
      unfold parity at g
      grind
  · have := outside i j u
    have := outside j k (mt eq.mpr u)
    have := outside k i (mt eq'.mpr (mt eq.mpr u))
    grind

private theorem onto (B : OneBoundary F q) {a : V × V × V} (ha : a ∈ faces F q) :
    ∃ f : ((↥((faces F q).erase a) → Prop) × (↥(inside F q) → Prop)) → (↥(edges F q) → Prop),
      Function.Surjective f := by
  classical
  let code (u : ↥(edges F q) → Prop) (t : ↥((faces F q).erase a)) :=
    parity (mark u) t.val.1 t.val.2.1 t.val.2.2
  let fill (v : ↥(inside F q) → Prop) (i : V) : Prop :=
    if h : i ∈ inside F q then v ⟨i, h⟩ else True
  refine ⟨fun w e => Function.invFun code w.1 e ↔ (fill w.2 e.val.1 ↔ fill w.2 e.val.2), ?_⟩
  intro u
  let g := Function.invFun code (code u)
  let l (i j : V) := mark u i j ↔ mark g i j
  have eq : code g = code u := Function.invFun_eq ⟨u, rfl⟩
  have s (i j : V) : l i j ↔ l j i := by unfold l; rw [symm u i j, symm g i j]
  have out (i j : V) (h : ¬q i j) : l i j := iff_of_true (off u h) (off g h)
  have zero (t) (ht : t ∈ (faces F q).erase a) : parity l t.1 t.2.1 t.2.2 := by
    have h := congrFun eq ⟨t, ht⟩
    dsimp only [code, parity, l] at h ⊢
    grind
  obtain ⟨p, hp⟩ := R.label l (missing R ha s out zero)
  obtain ⟨b, c, bc⟩ := B.1
  have same (i j : V) (e : Border F q i j) : p i ↔ p j :=
    (hp e.1).mp ((s i j).mpr (out j i e.2.2))
  let v (i : ↥(inside F q)) := p i.val ↔ p b
  have read (i j : V) (e : Edge F i j) (hi : q i j) : fill v i ↔ (p i ↔ p b) := by
    unfold fill
    split
    · rfl
    · rename_i n
      obtain ⟨k, g⟩ := boundary_or_inside R e hi n
      exact iff_of_true trivial (B.2 p same i k b c g bc)
  refine ⟨(code u, v), ?_⟩
  funext t
  obtain ⟨⟨i, j⟩, ht⟩ := t
  have e : Edge F i j := (mem_filter.mp (mem_filter.mp ht).1).2.1
  have qi : q i j := (mem_filter.mp (mem_filter.mp ht).1).2.2
  have qj : q j i := (mem_filter.mp ht).2.1
  have h := hp e
  have mu : mark u i j ↔ u ⟨(i, j), ht⟩ := by simp [mark, ht]
  have mg : mark g i j ↔ g ⟨(i, j), ht⟩ := by simp [mark, ht]
  change (g ⟨(i, j), ht⟩ ↔ (fill v i ↔ fill v j)) = u ⟨(i, j), ht⟩
  rw [read i j e qi, read j i (R.rev e) qj]
  unfold l at h
  grind

/-- If the boundary of a region in a finite spherical triangulation is nonempty and
connected, the number of triangles plus two is at most twice the number of interior
vertices plus the number of boundary darts. -/
theorem euler (B : OneBoundary F q) :
    (faces F q).card + 2 ≤ 2 * (inside F q).card + (border F q).card := by
  classical
  obtain ⟨x, y, e⟩ := B.1
  have pos := card_pos.mpr (show (border F q).Nonempty from
    ⟨(x, y), mem_filter.mpr ⟨mem_univ _, e⟩⟩)
  have inc := R.incidence
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (faces F q).card by omega)
  obtain ⟨f, hf⟩ := onto R B ha
  have h := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_prop, Fintype.card_coe,
    ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  have := card_erase_add_one ha
  omega

end SimpleGraph.UpwardFaces.Region
