/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RectangleUnion
import Mathlib.Tactic.FinCases

/-!
# Lattice drawings from disk incidence data

Subdividing an edge transfers one interior site to the vertex set.
Undoing an edge cut also removes a chord, so the total occupation
of each site can only decrease. This transfers a grid constructed
after rectangularization to the original disk.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

variable {x y z : ℤ × ℤ} {i : Fin 4} {p : Placement} {e : Dart} {w : ℕ}
  {V : Finset ℕ} {E : Multiset Dart}

/-- Reversing a side preserves its open segment. -/
theorem Between.rev (h : Between x y z i) : Between y x z (i + 2) :=
  ⟨h.2.rev, h.1.rev⟩

open Classical in
/-- Exactly one orientation of a segment contributes at an interior point. -/
theorem pair_hit (p : Placement) (z : ℤ × ℤ) (e : Dart) :
    ((pairOf e).map (edgeHit p z)).sum =
      if Between (p e.src) (p e.dst) z e.dir then 1 else 0 := by
  have he : Between (p e.rev.src) (p e.rev.dst) z e.rev.dir ↔
      Between (p e.src) (p e.dst) z e.dir := by
    refine ⟨fun h => ?_, Between.rev⟩
    have hr : Between (p e.rev.rev.src) (p e.rev.rev.dst) z e.rev.rev.dir := h.rev
    rwa [Dart.rev_rev] at hr
  simp only [pairOf, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, edgeHit, he]
  have hd : e.rev.dir = 0 ∨ e.rev.dir = 3 ↔ ¬(e.dir = 0 ∨ e.dir = 3) :=
    (by decide : ∀ i : Fin 4, i + 2 = 0 ∨ i + 2 = 3 ↔ ¬(i = 0 ∨ i = 3)) _
  grind

private theorem hit_split (z : ℤ × ℤ) (h₁ : Goes (p e.src) (p w) e.dir)
    (h₂ : Goes (p w) (p e.dst) e.dir) :
    ((pairOf e).map (edgeHit p z)).sum = vertexHit p z w +
      ((pairOf {e with dst := w}).map (edgeHit p z)).sum +
      ((pairOf {e with src := w}).map (edgeHit p z)).sum := by
  rw [pair_hit, pair_hit, pair_hit]
  cases e with
  | mk u i v =>
    fin_cases i <;> simp [vertexHit, Between, Goes, Prod.ext_iff] at * <;> grind

/-- A grid for the result of a subdivision and chord insertion
restricts to a grid for the original incidence data. -/
theorem EdgeCut.restrict {X Y : Finset ℕ × Multiset Dart}
    (hc : EdgeCut X Y) (hg : Grid Y.1 Y.2 p) : Grid X.1 X.2 p := by
  cases hc with
  | @cut V R e w v i hw _ =>
    change Grid (insert w V) (cutDarts e w v i + R) p at hg
    have h₁ : Goes (p e.src) (p w) e.dir :=
      hg.fits {e with dst := w} (by simp [cutDarts, pairOf])
    have h₂ : Goes (p w) (p e.dst) e.dir :=
      hg.fits {e with src := w} (by simp [cutDarts, pairOf])
    refine ⟨fun d hd => ?_, fun z => ?_⟩
    · change d ∈ pairOf e + R at hd
      simp only [pairOf, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hd
      rcases hd with (rfl | rfl) | h
      · exact h₁.trans h₂
      · exact (h₁.trans h₂).rev
      · exact hg.fits _ (Multiset.mem_add.mpr (.inr h))
    · have hb := hg.bound z
      have hn : 0 ≤ ((pairOf ⟨v, i, w⟩).map (edgeHit p z)).sum := by
        rw [pair_hit]; split <;> decide
      change (V.val.map (vertexHit p z)).sum + ((pairOf e + R).map (edgeHit p z)).sum ≤ 1
      simp only [Finset.insert_val_of_notMem hw, cutDarts, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_add, Multiset.sum_add, hit_split z h₁ h₂] at hb ⊢
      have hsame : (fun x => vertexHit p z x) = vertexHit p z := rfl
      rw [hsame] at hb
      omega

/-- Any disk admits an integer grid respecting the given directions
and counting at most one vertex or east or south edge interior per site. -/
theorem Disk.draw {F : Multiset (List Step)} (h : Disk V F) :
    ∃ p, Grid V (darts F) p := by
  obtain ⟨W, G, hg, hr, ht⟩ := h.rectangularize
  obtain ⟨p, hp⟩ := hg.coordinates hr
  have back {X Y : Finset ℕ × Multiset Dart} (hc : Relation.ReflTransGen EdgeCut X Y)
      (hy : Grid Y.1 Y.2 p) : Grid X.1 X.2 p := by
    induction hc with
    | refl => exact hy
    | tail _ h ih => exact ih (h.restrict hy)
  exact ⟨p, back ht (hg.grid hr hp)⟩

private theorem positive {A : Type} {S : Multiset A} {a : A} {f : A → ℤ} (ha : a ∈ S)
    (hf : ∀ x, 0 ≤ f x) (he : f a = 1) : 1 ≤ (S.map f).sum := by
  classical
  conv => rhs; rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons, he]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg fun _ h => by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h
    exact hf x)

private theorem unique {A : Type} {S : Multiset A} {a b : A} {f : A → ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hf : ∀ x, 0 ≤ f x) (he : f a = 1) (hg : f b = 1)
    (hs : (S.map f).sum ≤ 1) : a = b := by
  classical
  by_contra h
  have hp := positive ((Multiset.mem_erase_of_ne (Ne.symm h)).mpr hb) hf hg
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons, he] at hs
  omega

private theorem vh (p : Placement) (z : ℤ × ℤ) (u : ℕ) : 0 ≤ vertexHit p z u := by
  unfold vertexHit
  split <;> decide

private theorem eh (p : Placement) (z : ℤ × ℤ) (d : Dart) : 0 ≤ edgeHit p z d := by
  unfold edgeHit
  split <;> decide

/-- The vertices of a grid have distinct coordinates. -/
theorem Grid.injective (h : Grid V E p) : Set.InjOn p V := by
  intro u hu v hv he
  have hn : 0 ≤ (E.map (edgeHit p (p u))).sum := Multiset.sum_nonneg fun _ hx => by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hx
    exact eh _ _ x
  exact unique (show u ∈ V.val from hu) hv (vh p (p u)) (by simp [vertexHit])
    (by simp [vertexHit, he]) (by have := h.bound (p u); omega)

/-- At an interior point of the directed segment, either the forward or the reversed
side contributes one to the site count. -/
theorem hit_orientation (h : Between (p e.src) (p e.dst) z e.dir) :
    edgeHit p z e = 1 ∨ edgeHit p z e.rev = 1 := by
  have he := pair_hit p z e
  simp only [h, ↓reduceIte] at he
  simp only [pairOf, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] at he
  have h₁ := eh p z e
  have h₂ := eh p z e.rev
  omega

/-- In a grid, an edge represented in both orientations contains no grid vertex in its
interior. -/
theorem Grid.clear (h : Grid V E p) (he : e ∈ E) (hr : e.rev ∈ E) (hw : w ∈ V) :
    ¬Between (p e.src) (p e.dst) (p w) e.dir := by
  intro hb
  have hv := positive (show w ∈ V.val from hw) (vh p (p w)) (by simp [vertexHit])
  have hs := h.bound (p w)
  rcases hit_orientation hb with h' | h'
  · have := positive he (eh _ _) h'
    omega
  · have := positive hr (eh _ _) h'
    omega

/-- In a grid, two edges represented in both orientations that share an interior lattice
point coincide up to reversal. -/
theorem Grid.apart {d : Dart} (h : Grid V E p) (he : e ∈ E) (hr : e.rev ∈ E)
    (hd : d ∈ E) (ht : d.rev ∈ E) (ha : Between (p e.src) (p e.dst) z e.dir)
    (hb : Between (p d.src) (p d.dst) z d.dir) : e = d ∨ e = d.rev := by
  have hn : 0 ≤ (V.val.map (vertexHit p z)).sum := Multiset.sum_nonneg fun _ hx => by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hx
    exact vh _ _ x
  have hs : (E.map (edgeHit p z)).sum ≤ 1 := by have := h.bound z; omega
  rcases hit_orientation ha with h₁ | h₁ <;> rcases hit_orientation hb with h₂ | h₂
  · exact .inl (unique he hd (eh p z) h₁ h₂ hs)
  · exact .inr (unique he ht (eh p z) h₁ h₂ hs)
  · exact .inr (by rw [← unique hr hd (eh p z) h₁ h₂ hs, Dart.rev_rev])
  · left
    simpa only [Dart.rev_rev] using congrArg Dart.rev (unique hr ht (eh p z) h₁ h₂ hs)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
