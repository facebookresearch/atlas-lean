/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Galleries

/-!
# Marking a gallery of convex sets

The labels of the steps are convex carriers. Each step has a long segment on
its carrier joining two convex sets, with a mark far from both ends. The
resulting corridor controls distances and foreign intersections simultaneously.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V X : Type*} {T : Tree V} {δ : ℕ}

/-- A realization of the vertices by convex sets and of each step by a long
segment on its label. Distinct labels of steps from the same vertex have overlap
of diameter at most `δ`. -/
structure Marking (T : Tree V) (δ : ℕ) (F : Turns X (Set V)) (S : X → Set V) : Prop where
  /-- Each vertex represents a convex set. -/
  convex : ∀ i, T.Convex (S i)
  /-- The two sets at a step have bounded intersection with the carrier, and there
  is a mark far from both anchors along the carrier. -/
  span : ∀ ⦃i A j⦄, F.step i A j →
    T.Convex A ∧ T.Thin (2 * δ + 3) A (S i) ∧ T.Thin (2 * δ + 3) A (S j) ∧
    ∃ a ∈ A, a ∈ S i ∧ ∃ b ∈ A, b ∈ S j ∧ ∃ m, T.On a m b ∧
      4 * δ + 5 < T.dist m a ∧ 4 * δ + 5 < T.dist m b
  /-- Distinct carriers at a vertex have small overlap. -/
  overlap : ∀ ⦃i A j B k⦄, F.step i A j → F.step i B k → A ≠ B → T.Thin δ A B

namespace Marking

variable {F : Turns X (Set V)} {S : X → Set V}
variable {i j k : X} {A B Y W : Set V} {x y m a : V} {n : ℕ}

/-- A foreign convex set misses every set reachable from the starting vertex,
and meets the labels of steps from those vertices in diameter at most `δ`. -/
structure Foreign (T : Tree V) (δ : ℕ) (F : Turns X (Set V)) (S : X → Set V)
    (Y : Set V) (i : X) : Prop where
  /-- Convexity of the foreign set. -/
  convex : T.Convex Y
  /-- Disjointness throughout the component. -/
  miss : ∀ ⦃j n⦄, F.Reach i j n → Disjoint (S j) Y
  /-- Overlap bound for each carrier in the component. -/
  thin : ∀ ⦃j n A k⦄, F.Reach i j n → F.step j A k → T.Thin δ A Y

private theorem Foreign.next (h : Foreign T δ F S Y i) (s : F.step i A j) :
    Foreign T δ F S Y j :=
  ⟨h.convex, fun _ _ p => h.miss (p.prepend s), fun _ _ _ _ p => h.thin (p.prepend s)⟩

private def Approach (T : Tree V) (δ : ℕ) (Y A W : Set V) (x : V) : Prop :=
  ∃ B, T.Convex B ∧ T.Thin δ B Y ∧ x ∈ B ∧ (∃ b ∈ B, b ∈ W) ∧ (B = W ∨ T.Thin δ A B)

private theorem approach_end (hc : T.Convex W) (hd : Disjoint W Y) (hx : x ∈ W) :
    Approach T δ Y A W x :=
  ⟨W, hc, fun _ _ hw hy => (Set.disjoint_left.mp hd hw hy).elim,
    hx, ⟨x, hx, hx⟩, Or.inl rfl⟩

private theorem Approach.tail (h : Approach T δ Y A W x) (hc : T.Convex W)
    (hA : T.Convex A) (hW : T.Thin (2 * δ + 3) A W)
    (hm : m ∈ A) (ha : a ∈ A) (hw : a ∈ W) (hd : 4 * δ + 5 < T.dist m a) :
    ∀ u, T.On m u a → T.dist m u = δ + 1 → T.On m u x := by
  obtain ⟨B, hB, _, hx, ⟨b, hb, hb'⟩, h'⟩ := h
  intro u hu he
  rcases h' with rfl | h'
  · exact Tree.protected_end hA hc hW hm ha hw (by omega) hx hu
  · exact Tree.protected_tail hA hB hc hW h' hm ha hw (by omega) hx hb hb' hu he

private theorem Approach.gap (h : Approach T δ Y A W x) (hc : T.Convex W)
    (hA : T.Convex A) (hY : T.Convex Y) (hd : Disjoint W Y) (ht : T.Thin δ A Y)
    (ha : a ∈ A) (hw : a ∈ W) (hm : m ∈ A) : T.Clear δ Y x m := by
  obtain ⟨B, hB, ht', hx, ⟨b, hb, hb'⟩, _⟩ := h
  exact Tree.clear_gap hB hA hc hY hd ht' ht hx hb hb' hm ha hw

variable (d : Marking T δ F S)

include d

private theorem corridor (p : F.Gallery i A j B n) (h : Foreign T δ F S Y i)
    (hx : Approach T δ Y A (S i) x) (hy : y ∈ S j) :
    ∃ m ∈ A, T.Corridor δ Y x m y n := by
  induction p generalizing x with
  | @one i j A s =>
    obtain ⟨hA, hi, hj, a, ha, ha', b, hb, hb', m, hm, hl, hr⟩ := d.span s
    have hmA := hA ha hb hm
    have hiY := h.miss (n := 0) (Or.inl rfl)
    have hjY := h.miss (Turns.Gallery.one s).reach
    have hAY := h.thin (n := 0) (Or.inl rfl) s
    have hy' : Approach T δ Y A (S j) y := approach_end (d.convex _) hjY hy
    refine ⟨m, hmA, .step (hx.gap (d.convex _) hA h.convex hiY hAY ha ha' hmA) ?_ (.last ?_)⟩
    · exact Tree.guard_of_tails hA hAY ha hb hm (by omega) (by omega)
        (hx.tail (d.convex _) hA hi hmA ha ha' hl)
        (hy'.tail (d.convex _) hA hj hmA hb hb' hr)
    · intro u v hu hv gu gv
      exact hy'.gap (d.convex _) hA h.convex hjY hAY hb hb' hmA hu hv gu.symm gv.symm
  | @cons i j k A B C n s ne q ih =>
    obtain ⟨hA, hi, hj, a, ha, ha', b, hb, hb', m, hm, hl, hr⟩ := d.span s
    have hmA := hA ha hb hm
    have hiY := h.miss (n := 0) (Or.inl rfl)
    have hAY := h.thin (n := 0) (Or.inl rfl) s
    obtain ⟨w, t, _⟩ := q.first
    have hAB := d.overlap (F.flip s) t ne
    obtain ⟨z, hz, path⟩ := ih (h.next s)
      ⟨A, hA, hAY, hmA, ⟨b, hb, hb'⟩, Or.inr hAB.symm⟩ hy
    obtain ⟨hB, _, _, c, hc, hc', _⟩ := d.span t
    have hz' : Approach T δ Y A (S j) z :=
      ⟨B, hB, h.thin (Turns.Gallery.one s).reach t, hz, ⟨c, hc, hc'⟩, Or.inr hAB⟩
    refine ⟨m, hmA, .step (hx.gap (d.convex _) hA h.convex hiY hAY ha ha' hmA) ?_ path⟩
    exact Tree.guard_of_tails hA hAY ha hb hm (by omega) (by omega)
      (hx.tail (d.convex _) hA hi hmA ha ha' hl)
      (hz'.tail (d.convex _) hA hj hmA hb hb' hr)

/-- With a marking at scale `δ`, a gallery of length `n` forces distance at least
`n` between any two points in the respective endpoint sets. A convex set foreign
to the starting component meets the chord in diameter at most `2 * δ + 1`. -/
theorem chord (p : F.Gallery i A j B n) (h : Foreign T δ F S Y i)
    (hx : x ∈ S i) (hy : y ∈ S j) : n ≤ T.dist x y ∧ T.Clear δ Y x y := by
  obtain ⟨_, _, q⟩ := d.corridor p h
    (approach_end (d.convex _) (h.miss (n := 0) (Or.inl rfl)) hx) hy
  exact (q.chord h.convex).2

theorem length_le (p : F.Gallery i A j B n) (hx : x ∈ S i) (hy : y ∈ S j) :
    n ≤ T.dist x y := by
  have he : Foreign T δ F S ∅ i :=
    ⟨fun _ _ _ h => h.elim, fun _ _ _ => disjoint_bot_right, fun _ _ _ _ _ _ _ _ _ h => h.elim⟩
  exact (d.chord p he hx hy).1

theorem clear (p : F.Reach i j n) (h : Foreign T δ F S Y i)
    (hx : x ∈ S i) (hy : y ∈ S j) : T.Clear δ Y x y := by
  obtain rfl | ⟨_, _, _, q, _⟩ := p
  · intro u _ hu _ gu
    exact (Set.disjoint_left.mp (h.miss (n := 0) (Or.inl rfl)) (d.convex _ hx hy gu) hu).elim
  · exact (d.chord q h hx hy).2

end Marking
end MathlibExt.GroupTheory.AmalgamSQ
