/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Grid
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Order

/-!
# Joining the site passages along the spanning path
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain

open Boundary Tiles GapEstimates
open PartitionIntoFourCyclesPlanar (stretch)
open FlipDistancePointSetTriangulation.Hardness (parabola)
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

local notation "D" => (ℝ × ℝ) × (ℝ × ℝ)

variable {m : ℕ} {a b c g : Mark} {p q t u e : D} {ps : List (D)}
  {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r i j k : ι} {l : List ι}

private theorem side_trace (hp : Own m a p) (hq : Own m b q) (he : e ∈ sides p q) :
    ∃ i j, segment ℝ e.1 e.2 = trace (twin m a i, twin m b j) := by
  obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hp.ends
  obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hq.ends
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨i, j, by simp only [hi, hj, trace]⟩
  exact ⟨i', j', by simp only [hi', hj', trace]; apply segment_symm⟩

private theorem next_edge (he : e ∈ path p.1 (rails (q :: ps)) p.2) :
    e ∈ sides p q ∨ e ∈ path q.1 (rails ps) q.2 := by
  rw [rails_cons, path, path_split, path] at he
  simp only [sides, List.mem_cons, List.mem_append, List.not_mem_nil] at he ⊢
  tauto

private theorem extend (hp : Own m a p) (hq : Own m b q) (ht : Own m c t) (hu : Own m g u)
    (h : ClearOf m a b c g) (hr : Remote p q u ps) : Remote p q t (u :: ps) := by
  intro e he f hf
  rcases next_edge hf with hf | hf
  · obtain ⟨i, j, he'⟩ := side_trace hp hq he
    obtain ⟨k, l, hf'⟩ := side_trace ht hu hf
    rw [Apart, he', hf']
    exact h i j k l
  exact hr e he f hf

private theorem attach (hl : Link p q) (hs : Strips q (t :: ps)) (hr : Remote p q t ps) :
    Strips p (q :: t :: ps) := by
  rw [Strips]
  refine ⟨hl, hs, ?_⟩
  intro v vs h
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  exact hr

private def Tracks (d : Drawing) (s : ι → Site) (adj : ι → ι → Prop) (l : List ι)
    (p : D) (ps : List (D)) : Prop :=
  ∀ e ∈ path p.1 (rails ps) p.2, ∃ i ∈ l, ∃ j ∈ l, (i = j ∨ adj i j) ∧
    ∃ a b : Mark, Small d.bound a ∧ Small d.bound b ∧ a.x = (s i).pos ∧ b.x = (s j).pos ∧
      ∃ u v, segment ℝ e.1 e.2 = trace (twin d.bound a u, twin d.bound b v)

private theorem Tracks.cons (h : Tracks d s adj l p ps) (i : ι) : Tracks d s adj (i :: l) p ps := by
  intro e he
  obtain ⟨k, hk, j, hj, hr⟩ := h e he
  exact ⟨k, .tail _ hk, j, .tail _ hj, hr⟩

private theorem Tracks.step (h : Tracks d s adj l q ps) (hi : i ∈ l) (hj : j ∈ l)
    (hij : i = j ∨ adj i j) (ha : Small d.bound a) (hb : Small d.bound b)
    (ea : a.x = (s i).pos) (eb : b.x = (s j).pos) (hp : Own d.bound a p) (hq : Own d.bound b q) :
    Tracks d s adj l p (q :: ps) := by
  intro e he
  rcases next_edge he with he | he
  · exact ⟨i, hi, j, hj, hij, a, b, ha, hb, ea, eb, side_trace hp hq he⟩
  exact h e he

private structure Data (d : Drawing) (s : ι → Site) (adj : ι → ι → Prop) (r : ι) : Prop where
  board : Board d s adj r
  est : Estimates d.bound (scale d.bound)
  small : ∀ i, ∀ p ∈ ports d.bound (s i), Small d.bound ⟨(s i).pos, p⟩
  clear : ∀ i j k l, adj i j → adj k l →
    Separate ((s i).pos, (s j).pos) ((s k).pos, (s l).pos) →
    Disjoint (trace ((s i).pos, (s j).pos)) (trace ((s k).pos, (s l).pos))
  outside : ∀ i a c, (s i).other = .corner a c → 0 < tri (s i).pos a c ∧
    (tri (s i).pos a (s i).wire < 0 ∨ tri (s i).pos (s i).wire c < 0)

private theorem Tracks.remote (h : Tracks d s adj l t ps) (G : Data d s adj r)
    (hi : i ∉ l) (hj : j ∉ l) (hij : i = j ∨ adj i j) (ha : Small d.bound a) (hb : Small d.bound b)
    (ea : a.x = (s i).pos) (eb : b.x = (s j).pos) (hp : Own d.bound a p) (hq : Own d.bound b q) :
    Remote p q t ps := by
  intro e he f hf
  obtain ⟨k, hk, k', hk', hkk', c, g, hc, hg, ec, eg, i', j', hf'⟩ := h f hf
  obtain ⟨u, v, he'⟩ := side_trace hp hq he
  rw [Apart, he', hf']
  exact distant G.board G.est G.clear ha hb hc hg ea eb ec eg hij hkk'
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) u v i' j'

private def allowance (m : ℕ) : ℤ := 2 * scale m ^ 780 + 6 * scale m ^ 775

private def word (m : ℕ) (l : List Site) := (l.flatMap (points m)).map pt

private def Ends (ps : List (D)) := ps.flatMap fun p => [p.1, p.2]

private structure Chain (d : Drawing) (s : ι → Site) (adj : ι → ι → Prop)
    (j : ι) (l : List ι) (a b : Mark) (ps : List (D)) : Prop where
  small : Small d.bound b
  pos : b.x = (s j).pos
  strips : Strips (bar d.bound a) ((bar d.bound b).swap :: ps)
  tracks : Tracks d s adj (j :: l) (bar d.bound b).swap ps
  perm : (Ends ((bar d.bound b).swap :: ps)).Perm (word d.bound ((j :: l).map s))
  cost : Boundary.cost (bar d.bound a) ((bar d.bound b).swap :: ps) ≤
    (((((l.length : ℤ) + 1) * allowance d.bound) : ℤ) : ℝ)

private theorem bridge (G : Data d s adj r) (ha : Small d.bound a) (hb : Small d.bound b)
    (hne : a.x ≠ b.x) (ea : a.p.ray = direction d.bound a b)
    (eb : b.p.ray = direction d.bound b a) :
    Paid (scale d.bound ^ 780 + scale d.bound ^ 775) (bar d.bound a) (bar d.bound b).swap := by
  have hn := coarse_ne G.board.large ha.1 hb.1 hne
  apply paid (a := a) (c := b) (.inl rfl) (.inr rfl)
  · exact aligned G.board.large G.est ha hb (ea.symm ▸ sub_ne_zero.mpr hn.symm) ea
  exact aligned G.board.large G.est hb ha (eb.symm ▸ sub_ne_zero.mpr hn) eb

private theorem end_site (G : Data d s adj r) (ha : Small d.bound a)
    (ea : a.x = (s i).pos) (ra : a.p.ray = coarse d.bound (s j).pos - coarse d.bound a.x)
    (hne : i ≠ j) (hij : adj i j) (ht : (s j).other = .terminal) :
    ∃ b ps, Chain d s adj j [] a b ps := by
  let b : Mark := ⟨(s j).pos, ⟨0, coarse d.bound (s j).wire - coarse d.bound (s j).pos,
    (0, 0), -1⟩⟩
  have hb : Small d.bound b := G.small j _ (by simp [ports, ht])
  have hw := (G.board.edges _ _).mp (G.board.symmetric _ _ hij)
  simp only [neighbors, ht, List.mem_cons, List.not_mem_nil, or_false] at hw
  have hl := bridge G ha hb (ea.symm ▸ G.board.different.ne hne) ra
    (by simp only [direction, b, ea, hw])
  refine ⟨b, [], hb, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Strips]
    exact ⟨hl.1, trivial, by simp⟩
  · intro e he
    have h : e = (bar d.bound b).swap := List.mem_singleton.mp he
    subst e
    obtain ⟨⟨i, hi⟩, ⟨j', hj⟩⟩ := (show Own d.bound b (bar d.bound b).swap from .inr rfl).ends
    exact ⟨j, by simp, j, by simp, .inl rfl, b, b, hb, hb, rfl, rfl, i, j', by rw [hi, hj]; rfl⟩
  · have hp := (show Own d.bound b (bar d.bound b).swap from .inr rfl).perm
    simpa [Ends, word, points, ports, ht, b, twin] using hp
  rw [cost, cost]
  have ht' := hl.2
  have hn := scale_ge G.board.large
  have hpos : 0 ≤ (↑(scale d.bound) : ℝ) ^ 775 := by positivity
  simp only [List.length_nil, allowance]
  push_cast at ht' ⊢
  linarith only [ht', hpos]

private theorem join (G : Data d s adj r) (ha : Small d.bound a)
    (ea : a.x = (s i).pos) (ra : a.p.ray = coarse d.bound (s j).pos - coarse d.bound a.x)
    (hn : (i :: j :: k :: l).Nodup) (hij : adj i j) (hjk : adj j k)
    {x y : Port} (hx : Small d.bound ⟨(s j).pos, x⟩) (hy : Small d.bound ⟨(s j).pos, y⟩)
    (rx : x.ray = coarse d.bound (s i).pos - coarse d.bound (s j).pos)
    (pass : Pass d.bound (s j).pos (ports d.bound (s j)) a b x y)
    (h : Chain d s adj k l ⟨(s j).pos, y⟩ b ps) :
    ∃ b ps, Chain d s adj j (k :: l) a b ps := by
  let X : Mark := ⟨(s j).pos, x⟩
  let Y : Mark := ⟨(s j).pos, y⟩
  have hX : Own d.bound X (bar d.bound X).swap := .inr rfl
  have hY : Own d.bound Y (bar d.bound Y) := .inl rfl
  have hA : Own d.bound a (bar d.bound a) := .inl rfl
  have hB : Own d.bound b (bar d.bound b).swap := .inr rfl
  have hn' := List.nodup_cons.mp hn
  have hne := not_or.mp (mt List.mem_cons.mpr hn'.1)
  have nj := (List.nodup_cons.mp hn'.2).1
  have he : a.x ≠ X.x := by rw [ea]; exact G.board.different.ne hne.1
  have hl := bridge G ha hx he ra (by simp only [direction, ea, rx])
  have hr := h.tracks.remote G hne.2 nj (.inr hij) ha hx ea rfl hA hX
  have hy' := (h.tracks.cons j).step (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (.inr hjk) hy h.small rfl h.pos hY hB
  have ht := h.cost
  have ht₁ := hl.2
  have hn₀ := scale_ge G.board.large
  have hpos : 0 ≤ (↑(scale d.bound) : ℝ) ^ 775 := by positivity
  let pts := fun p : Port => [pt (twin d.bound ⟨(s j).pos, p⟩ false),
    pt (twin d.bound ⟨(s j).pos, p⟩ true)]
  have hpts : (ports d.bound (s j)).flatMap pts = (points d.bound (s j)).map pt := by
    simp [pts, points, twin, List.map_flatMap]
  cases pass with
  | bend hp hxy hc =>
    have hr' := h.tracks.remote G nj nj (.inl rfl) hx hy rfl rfl hX hY
    refine ⟨X, bar d.bound Y :: (bar d.bound b).swap :: ps, hx, rfl, ?_, ?_, ?_, ?_⟩
    · exact attach hl.1 (attach hxy.1 h.strips hr') (extend hA hX hY hB hc hr)
    · exact hy'.step (List.mem_cons_self ..) (List.mem_cons_self ..) (.inl rfl) hx hy
        rfl rfl hX hY
    · have hm := hp.flatMap_right pts
      rw [hpts] at hm
      have hl' := (hX.perm.append hY.perm).trans hm
      exact (hl'.append h.perm).trans (by simp [word])
    rw [cost, cost]
    have ht₂ := hxy.2
    unfold allowance at ht ⊢
    push_cast at ht ht₁ ht₂ ⊢
    rw [List.length_cons]
    push_cast
    linarith only [ht, ht₁, ht₂, hpos]
  | corner z t hp ho hxt hty h₁ h₂ h₃ =>
    have hz := G.small j z (hp.mem_iff.mp (by simp))
    have hrt := h.tracks.remote G nj nj (.inl rfl) hx hz rfl rfl hX ho
    have hry := h.tracks.remote G nj nj (.inl rfl) hz hy rfl rfl ho hY
    refine ⟨X, t :: bar d.bound Y :: (bar d.bound b).swap :: ps, hx, rfl, ?_, ?_, ?_, ?_⟩
    · exact attach hl.1 (attach hxt.1 (attach hty.1 h.strips hry)
        (extend hX ho hY hB h₃ hrt)) (extend hA hX ho hY h₁ (extend hA hX hY hB h₂ hr))
    · have hh := hy'.step (List.mem_cons_self ..) (List.mem_cons_self ..) (.inl rfl) hz hy
        rfl rfl ho hY
      exact hh.step (List.mem_cons_self ..) (List.mem_cons_self ..) (.inl rfl) hx hz
        rfl rfl hX ho
    · have hm := hp.flatMap_right pts
      rw [hpts] at hm
      have hl' := (hX.perm.append (ho.perm.append hY.perm)).trans hm
      exact (hl'.append h.perm).trans (by simp [word])
    rw [cost, cost, cost]
    have ht₂ := hxt.2
    have ht₃ := hty.2
    unfold allowance at ht ⊢
    push_cast at ht ht₁ ht₂ ht₃ ⊢
    rw [List.length_cons]
    push_cast
    linarith only [ht, ht₁, ht₂, ht₃]

private theorem build (G : Data d s adj r) (ha : Small d.bound a)
    (ea : a.x = (s i).pos) (ra : a.p.ray = coarse d.bound (s j).pos - coarse d.bound a.x)
    (hn : (i :: j :: l).Nodup) (hc : (i :: j :: l).IsChain adj)
    (hr : r ∉ j :: l) (ht : (s ((j :: l).getLast (by simp))).other = .terminal)
    (hw : UsesWire s (i :: j :: l)) : ∃ b ps, Chain d s adj j l a b ps := by
  induction l generalizing a i j with
  | nil =>
    have hi : i ≠ j := by simpa using hn.notMem
    exact end_site G ha ea ra hi hc.rel ht
  | cons k l ih =>
    have hj : j ≠ r := fun e => hr (by simp [e])
    have hik : i ≠ k := fun e => hn.notMem (by simp [e])
    have hs : (j :: k :: l).IsChain adj := hc.tail
    obtain ⟨x, y, hx, hy, rx, ry, hp⟩ := across G.board G.est (G.small j)
      (G.outside j) hj hc.rel hs.rel hik (hw 0 (by simp))
    have hw' : UsesWire s (j :: k :: l) := fun n en =>
      hw (n + 1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using en)
    obtain ⟨b, ps, hb⟩ := ih hy rfl ry hn.tail hs
      (fun h => hr (List.mem_cons_of_mem _ h)) ht hw'
    exact join G ha ea ra hn hc.rel hs.rel hx hy rx
      (hp a b ha hb.small (by rw [ea]) (by rw [hb.pos])) hb

private theorem total_bound (h : Board d s adj r) :
    (d.rest.length : ℤ) * allowance d.bound ≤ budget d := by
  have hn := scale_ge h.large
  have hcount : (d.rest.length : ℤ) ≤ (d.bound : ℤ) ^ 3 := by exact_mod_cast (by
    have := h.count
    omega : d.rest.length ≤ d.bound ^ 3)
  have h₁ := step (n := d.bound) (by have := h.large; omega) (show 3 < 50 by decide)
  have h₂ : 6 * (d.rest.length : ℤ) ≤ scale d.bound := by unfold scale; omega
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ scale d.bound ^ 775 by positivity)
  rw [← pow_succ'] at h₃
  have h₄ := pow_le_pow_right₀ (a := scale d.bound) (by omega) (show 775 + 1 ≤ 780 by decide)
  unfold budget allowance
  linarith only [h₃, h₄]

private def first (d : Drawing) : Mark :=
  ⟨(0, 0), ⟨0, coarse d.bound d.start.wire, (0, 0), -1⟩⟩

private theorem zero_coarse (m : ℕ) : coarse m (0, 0) = (0, 0) := Prod.ext rfl rfl

private theorem base (h : Board d s adj r) (hj : j ≠ r) (hw : d.start.wire = (s j).pos) :
    bar d.bound (first d) = (((0 : ℝ), (rise d : ℝ)), Anchors.B) := by
  have h₁ := h.cone j hj
  have h₂ : 0 < (s j).pos.1 := (abs_nonneg _).trans_lt h₁
  have h₃ : 0 < (coarse d.bound d.start.wire).1 := by
    rw [hw]
    have h₄ := neg_le_abs (s j).pos.2
    have hb := h.large
    have hi : 0 < index d.bound (s j).pos := by
      have hx := le_mul_of_one_le_left h₂.le (show 1 ≤ 2 * (d.bound : ℤ) by omega)
      unfold index
      omega
    change 0 < (d.bound : ℤ) ^ 40 * (s j).pos.1 + index d.bound (s j).pos
    positivity
  have hc : center d.bound (first d).x (first d).p = (0, 0) := by
    simp [first, center, zero_coarse, index, moment, parabola, mul, stretch, Prod.mk_add_mk]
  have hd : delta (scale d.bound) (first d).x (first d).p = (0, rise d) := by
    simp [first, delta, tilt, h₃.ne', mul, stretch, rise]
  unfold bar
  simp only [twin, hc, hd, Bool.false_eq_true, ite_false, ite_true]
  simp [first, pt, realPt, Anchors.B, Prod.mk_add_mk]

/-- On a board with the scale and port bounds, disjoint nonincident
edges, and the positive turn and exterior wire conditions at each
corner, suppose a simple path from the root has a nonempty tail
permuting the remaining sites, ends at a terminal, and uses every
interior wire. Its passages give a strip chain from the vertical base
with the ordinary points as rails up to permutation, within budget. -/
theorem assemble (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hs : ∀ i, ∀ p ∈ ports d.bound (s i), Small d.bound ⟨(s i).pos, p⟩)
    (hclear : ∀ i j k l, adj i j → adj k l →
      Separate ((s i).pos, (s j).pos) ((s k).pos, (s l).pos) →
      Disjoint (trace ((s i).pos, (s j).pos)) (trace ((s k).pos, (s l).pos)))
    (hout : ∀ i a c, (s i).other = .corner a c → 0 < tri (s i).pos a c ∧
      (tri (s i).pos a (s i).wire < 0 ∨ tri (s i).pos (s i).wire c < 0))
    (hn : (r :: j :: l).Nodup) (hc : (r :: j :: l).IsChain adj)
    (hp : ((j :: l).map s).Perm d.rest) (ht : (s ((j :: l).getLast (by simp))).other = .terminal)
    (hw : UsesWire s (r :: j :: l)) :
    let start := (((0 : ℝ), (rise d : ℝ)), Anchors.B)
    ∃ ps, (rails ps).Perm (ordinary d) ∧ Strips start ps ∧ cost start ps ≤ (budget d : ℝ) := by
  have h₀ := hs r
  simp only [h.start, h.origin, ports, h.terminal, zero_coarse, List.mem_singleton] at h₀
  have ha : Small d.bound (first d) := h₀ _ (by simp [show ((0, 0) : Z) = 0 from rfl])
  have ha' : (first d).x = (s r).pos := by rw [h.start, h.origin]; rfl
  have hj : j ≠ r := fun e => hn.notMem (by simp [e])
  have he' := (h.edges _ _).mp hc.rel
  simp only [h.start, neighbors, h.terminal, List.mem_singleton] at he'
  have ra : (first d).p.ray = coarse d.bound (s j).pos - coarse d.bound (first d).x := by
    simp only [first, zero_coarse, he']
    exact (sub_zero _).symm
  obtain ⟨b, ps, hb⟩ := build ⟨h, he, hs, hclear, hout⟩ ha ha' ra hn hc hn.notMem ht hw
  dsimp only
  rw [← base h hj he'.symm]
  refine ⟨(bar d.bound b).swap :: ps, (rails_perm _).trans (hb.perm.trans ?_), hb.strips, ?_⟩
  · exact (hp.flatMap_right (points d.bound)).map pt
  have hl := hp.length_eq
  rw [List.length_map, List.length_cons] at hl
  refine hb.cost.trans (Int.cast_le.mpr ?_)
  simpa only [← hl, Nat.cast_add, Nat.cast_one] using total_bound h

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain
