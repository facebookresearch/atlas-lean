/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.TileDrawing

/-!
# A straight-line drawing of the whole layout

Use half-open boxes for the vertices. The closed boxes of two blocks may touch, but
the midpoint of each drawn segment is strictly inside its owner's box. Thus a coordinate
projection separates segments owned by different blocks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing

open PartitionIntoPerfectMatchings (Graph)

variable {t : Triples} {b c i j r : ℕ}

private noncomputable def tile (t : Triples) (b : ℕ) : Tile :=
  if b < t.count then .clause else .grid (t.cell (t.row b) (t.col b))

private def origin (t : Triples) (b : ℕ) : Point :=
  if b < t.count then (1200 * b, 0) else (200 * (t.col b : ℤ), 200 * (t.row b : ℤ))

private noncomputable def loc (t : Triples) (b i : ℕ) : Point :=
  origin t b + (tile t b).atVertex i

private theorem array (hr : r < t.width) (hc : c < t.width) :
    tile t (t.block r c) = .grid (t.cell r c) ∧
    origin t (t.block r c) = (200 * (c : ℤ), 200 * (r : ℤ)) := by
  obtain ⟨hl, _, e, g⟩ := Triples.block_spec hr hc
  simp [tile, origin, not_lt_of_ge hl, e, g]

private noncomputable def low (t : Triples) (b : ℕ) : Point :=
  origin t b + (tile t b).box.1

private noncomputable def high (t : Triples) (b : ℕ) : Point :=
  origin t b + (tile t b).box.2

private def Before (t : Triples) (b c : ℕ) : Prop :=
  (high t b).1 ≤ (low t c).1 ∨ (high t b).2 ≤ (low t c).2

private theorem boxes (hb : b < t.layout.size) (hc : c < t.layout.size) (hn : b ≠ c) :
    Before t b c ∨ Before t c b := by
  have distinct (hb' : ¬b < t.count) (hc' : ¬c < t.count) :
      t.row b ≠ t.row c ∨ t.col b ≠ t.col c := by
    obtain ⟨_, _, eb⟩ := (Triples.locate hb).resolve_left hb'
    obtain ⟨_, _, ec⟩ := (Triples.locate hc).resolve_left hc'
    by_contra! h
    rw [h.1, h.2, ec] at eb
    exact hn eb.symm
  unfold Before high low
  by_cases h : b < t.count <;> by_cases g : c < t.count <;>
    simp only [tile, origin, h, g, ↓reduceIte, Tile.box, Prod.fst_add, Prod.snd_add] <;>
    omega

private noncomputable def pos (t : Triples) (v : Fin (12 * t.layout.size)) : Point :=
  loc t (v.val / 12) (v.val % 12)

private theorem unique (t : Triples) : Function.Injective (pos t) := by
  have bounds (b i : ℕ) (hi : i < 12) :
      (low t b).1 ≤ (loc t b i).1 ∧ (loc t b i).1 < (high t b).1 ∧
      (low t b).2 ≤ (loc t b i).2 ∧ (loc t b i).2 < (high t b).2 := by
    simpa only [loc, high, low, Prod.fst_add, Prod.snd_add, add_le_add_iff_left,
      add_lt_add_iff_left] using (tile t b).vertex_bounds hi
  intro v w e
  unfold pos at e
  have eq : v.val / 12 = w.val / 12 := by
    by_contra hn
    have hv := bounds (v.val / 12) (v.val % 12) (by omega)
    have hw := bounds (w.val / 12) (w.val % 12) (by omega)
    rw [e] at hv
    have q := boxes (t := t) (by omega) (by omega) hn
    unfold Before at q
    omega
  unfold loc at e
  rw [eq] at e
  have em := Tile.injective (i := v.val % 12) (j := w.val % 12) (by omega) (by omega)
    (add_left_cancel e)
  exact Fin.ext (by omega)

private def Stroke (t : Triples) (p q : Point) : Prop :=
  ∃ b < t.layout.size, ∃ a d, (a, d) ∈ (tile t b).segments ∧
    p = origin t b + a ∧ q = origin t b + d

private theorem joins (h : t.Seam b i c j) : Stroke t (loc t b i) (loc t c j) := by
  refine ⟨b, h.spec.1, ?_⟩
  unfold loc
  cases h with
  | base c hc =>
    have h0 : 0 < t.width := by omega
    have hb : c / 6 < t.count := by unfold Triples.width at hc; omega
    have e : tile t (c / 6) = .clause := by simp [tile, hb]
    rw [e, (array h0 hc).1, (array h0 hc).2, Tile.south ((Triples.active h0 hc).1.mpr
      ⟨by omega, by omega⟩)]
    refine ⟨_, _, Tile.base (show c % 6 < 6 by omega), rfl, ?_⟩
    simp only [origin, hb, ↓reduceIte]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  | up r c hc h =>
    have hr : r < t.width := by omega
    have hr' : r + 1 < t.width := by omega
    rw [(array hr hc).1, (array hr' hc).1, (array hr hc).2, (array hr' hc).2,
      Tile.south ((Triples.active hr' hc).1.mpr h)]
    refine ⟨_, _, Tile.up ((Triples.active hr hc).2.1.mpr h), rfl, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add]
    omega
  | across r c hr h =>
    have bound : t.mate r < t.width := (Triples.mate_spec (t := t) hr).1
    have hc : c < t.width := by omega
    have hc' : c + 1 < t.width := by omega
    rw [(array hr hc).1, (array hr hc').1, (array hr hc).2, (array hr hc').2,
      Tile.west ((Triples.active hr hc').2.2.1.mpr ⟨by omega, h.2⟩)]
    refine ⟨_, _, Tile.across ((Triples.active hr hc).2.2.2.mpr h), rfl, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add]
    omega

private theorem strokes (hb : b < t.layout.size) (hi : i < 12) (hj : j < 12)
    (h : t.layout.Near b i c j) :
    Stroke t (loc t b i) (loc t c j) ∨ Stroke t (loc t c j) (loc t b i) := by
  rcases h with ⟨rfl, he⟩ | ⟨ht, hd⟩
  · have e : t.layout.shape b = (tile t b).shape := by
      by_cases h : b < t.count <;> simp [tile, Triples.layout, h, Tile.shape]
    rw [e] at he
    have hn : i ≠ j := by
      rintro rfl
      have hne := ((tile t b).shape.neighbors hi).2.2.2
      exact he.2.elim hne.1 (fun h => h.elim hne.2.1 hne.2.2)
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact .inl ⟨b, hb, _, _, Tile.internal hi hlt he, rfl, rfl⟩
    exact .inr ⟨b, hb, _, _, Tile.internal hj hgt
      (((tile t b).shape.symm hi hj).mp he), rfl, rfl⟩
  obtain ⟨d, k, hs | hs⟩ := Triples.covered hb hi ht
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.symm.trans hs.spec.2.2.2.2.2.2.2.1)
    exact .inl (joins hs)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.symm.trans hs.spec.2.2.2.2.2.2.2.2)
  exact .inr (joins hs)

private theorem separate {p q u v : Point} (e : Stroke t p q) (g : Stroke t u v)
    (ne : (p, q) ≠ (u, v)) : Apart p q u v := by
  obtain ⟨b, hb, a, a', ha, rfl, rfl⟩ := e
  obtain ⟨c, hc, d, d', hd, rfl, rfl⟩ := g
  by_cases h : b = c
  · subst c
    refine (Tile.apart ha hd ?_).translate _
    rintro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ne rfl
  have h1 := Tile.contained ha
  have h2 := Tile.contained hd
  have e := boxes hb hc h
  simp only [Tile.inside, decide_eq_true_eq] at h1 h2
  simp only [Before, low, high, Prod.fst_add, Prod.snd_add] at e
  rcases e with (ex | ey) | (ex | ey)
  · refine ⟨(1, 0), ?_⟩
    simp [separates, gap, proj]
    omega
  · refine ⟨(0, 1), ?_⟩
    simp [separates, gap, proj]
    omega
  · refine ⟨(1, 0), ?_⟩
    simp [separates, gap, proj]
    omega
  · refine ⟨(0, 1), ?_⟩
    simp [separates, gap, proj]
    omega

private theorem placed (h : 0 < t.count) {v w : Fin (12 * t.layout.size)}
    (e : (Graph t.layout.instanceOf).Adj v w) :
    Stroke t (pos t v) (pos t w) ∨ Stroke t (pos t w) (pos t v) := by
  have adj := (Layout.adj (Triples.wired h) v w).mp e
  exact strokes (by omega) (by omega) (by omega) adj

/-- For any nonempty table the whole layout has a crossing-free straight-line drawing,
regardless of the satisfiability of the table. -/
theorem planar (h : 0 < t.count) : (Graph t.layout.instanceOf).IsPlanar := by
  let f (v : Fin (12 * t.layout.size)) := plot (pos t v)
  have inj : Function.Injective f := by
    intro v w e
    apply unique t
    have ex := congrArg Prod.fst e
    have ey := congrArg Prod.snd e
    simp only [f, plot] at ex ey
    exact Prod.ext (by exact_mod_cast ex) (by exact_mod_cast ey)
  refine .inr ⟨f, inj, fun _ _ e => inj.ne e.ne, ?_⟩
  intro v w x y e g hne p hp
  have np : (pos t v, pos t w) ≠ (pos t x, pos t y) := by
    rintro eq
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    exact hne (by rw [unique t a, unique t b])
  have nq : (pos t w, pos t v) ≠ (pos t x, pos t y) := by
    rintro eq
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    apply hne
    rw [unique t a, unique t b, Set.pair_comm]
  have a : Apart (pos t v) (pos t w) (pos t x) (pos t y) := by
    rcases placed h e with he | he <;> rcases placed h g with hg | hg
    · exact separate he hg np
    · exact (separate hg he (fun eq => nq (congrArg Prod.swap eq.symm))).flip.symm
    · exact (separate he hg nq).flip
    exact (separate hg he (fun eq => np (congrArg Prod.swap eq.symm))).flip.symm.flip
  exact a.meet hp.1 hp.2

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing
