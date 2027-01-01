/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Framework

/-! # Attaching the centers and terminal pins to a straight-line drawing

Insert the centers first. A satellite can then be attached either to the original link or to
the edge joining the corresponding endpoint to the center. Retain only the required edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

private def stages (es : List Edge) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → Edge) :=
  ((List.range n).filter fun z => decide (P z ∧ g z ∈ es)).map fun z => (z, g z)

private def extend (es : List Edge) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → Edge) :=
  es ++ forks (stages es n P g)

private def Within (es : List Edge) (Q : ℕ → Prop) := ∀ e ∈ es, Q e.1 ∧ Q e.2

private theorem extended {es : List Edge} {n : ℕ} {P Q : ℕ → Prop} [DecidablePred P] {g : ℕ → Edge}
    (hd : Drawable es) (hw : Within es Q) (h : ∀ u, P u → ¬Q u) :
    Drawable (extend es n P g) ∧ Within (extend es n P g) (fun z => Q z ∨ z < n ∧ P z) := by
  have spec {t} (ht : t ∈ stages es n P g) : t.1 < n ∧ P t.1 ∧ t.2 ∈ es := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hz
  constructor
  · apply hd.forks
    · simp only [stages, List.map_map, Function.comp_def]
      rw [show (fun x : ℕ => x) = id from rfl, List.map_id]
      exact List.nodup_range.filter _
    · intro t ht e he
      exact ⟨fun eq => h _ (spec ht).2.1 (eq.symm ▸ (hw e he).1),
        fun eq => h _ (spec ht).2.1 (eq.symm ▸ (hw e he).2)⟩
    · intro t ht; exact ⟨_, (spec ht).2.2, .inl rfl⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨.inl (hw e he).1, .inl (hw e he).2⟩
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hz, hp, hg⟩ := spec ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.inl (hw _ hg).1, .inr ⟨hz, hp⟩⟩
    · exact ⟨.inl (hw _ hg).2, .inr ⟨hz, hp⟩⟩

private theorem extend_mem {es : List Edge} {n z : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {g : ℕ → Edge} {e : Edge} (hz : z < n) (hp : P z) (hg : g z = e) (he : e ∈ es) :
    (e.1, z) ∈ extend es n P g ∧ (e.2, z) ∈ extend es n P g := by
  have ht : (z, e) ∈ stages es n P g := List.mem_map.mpr ⟨z, List.mem_filter.mpr
    ⟨List.mem_range.mpr hz, decide_eq_true ⟨hp, hg.symm ▸ he⟩⟩, by rw [hg]⟩
  exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ht, List.mem_cons_self⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ht, by simp⟩)⟩

private def Board.baseVertex (b : Board) (z : ℕ) : Prop :=
  z < b.area * 82 ∧ ((b.coords z).1 < 8 ∨ 46 ≤ (b.coords z).1)

private theorem Board.frame_bound (b : Board) : Within b.frame b.baseVertex := by
  have bound {r c k : ℕ} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1) (hk : k < 44) :
      b.baseVertex (b.point r c k) := by
    unfold baseVertex point
    rw [b.coords_atPos hr hc]
    exact ⟨b.atPos_lt hr hc (by split <;> omega), by dsimp only; split <;> omega⟩
  intro e he
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp he
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hr hc
  have hr : r ≤ b.m := by omega
  have hc : c ≤ 2 * b.n + 1 := by omega
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact ⟨bound hr hc (inner_endpoints hd).1, bound hr hc (inner_endpoints hd).2⟩
    · split at h
      next hl =>
        obtain rfl := List.mem_singleton.mp h
        exact ⟨bound hr hc (by decide : 20 < 44), bound hl hc (by decide : 13 < 44)⟩
      next => simp at h
  · split at h
    next hl =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨bound hr hc (by decide : 24 < 44), bound hr hl (by decide : 14 < 44)⟩
      · exact ⟨bound hr hc (by decide : 13 < 44), bound hr hl (by decide : 13 < 44)⟩
    next => simp at h

private def Board.centerEdge (b : Board) (z : ℕ) : Edge :=
  let (s, r, c) := b.coords z
  b.link r c (s - 82)

private def Board.first (b : Board) : List Edge :=
  extend b.frame (b.area * 101) (fun z => 82 ≤ (b.coords z).1) b.centerEdge

private def Board.negLink (b : Board) (r c k : ℕ) : Bool :=
  if k < 16 then decide (coeff (b.flag r (c - 1)) k < 0) else k == 18

private def Board.pinEdge (b : Board) (z : ℕ) : Edge :=
  let (s, r, c) := b.coords z
  let k := s - (if s < 27 then 8 else 27)
  let e := b.link r c k
  if b.negLink r c k then (if s < 27 then e.1 else e.2, b.atPos (82 + k) r c) else e

private def Board.second (b : Board) : List Edge :=
  extend b.first (b.area * 101) (fun z => 8 ≤ (b.coords z).1 ∧ (b.coords z).1 < 46) b.pinEdge

private theorem Board.second_spec (b : Board) :
    Drawable b.second ∧ Within b.second (fun z => z < b.area * 101) := by
  have h₁ : ∀ z, 82 ≤ (b.coords z).1 → ¬b.baseVertex z := by
    intro z hz h
    have hx := Nat.div_lt_of_lt_mul (show z < b.area * 82 from h.1)
    exact (not_lt.mpr hz) hx
  obtain ⟨hd, hw⟩ := extended (g := b.centerEdge) (n := b.area * 101)
    b.frame_drawable b.frame_bound h₁
  have h₂ : ∀ z, (8 ≤ (b.coords z).1 ∧ (b.coords z).1 < 46) →
      ¬(b.baseVertex z ∨ z < b.area * 101 ∧ 82 ≤ (b.coords z).1) := by
    unfold baseVertex; intro z hz; omega
  obtain ⟨hd', hw'⟩ := extended (g := b.pinEdge) (n := b.area * 101) hd hw h₂
  refine ⟨hd', ?_⟩
  intro e he
  have := hw' e he
  simp only [baseVertex] at this
  omega

private def Board.holds (b : Board) (e : Edge) : Prop := ∃ d ∈ b.second, Same e d

private def Board.ready (b : Board) (r c k : ℕ) : Prop :=
  r ≤ b.m ∧ c ≤ 2 * b.n + 1 ∧ k < 19 ∧ b.link r c k ∈ b.frame

variable {b : Board} {r c k i j : ℕ}

private theorem Board.in_frame {d : Edge} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1)
    (hd : d ∈ innerBars) : (b.point r c d.1, b.point r c d.2) ∈ b.frame := by
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), List.mem_flatMap.mpr
    ⟨c, List.mem_range.mpr (by omega), List.mem_append_left _ (List.mem_append_left _ ?_)⟩⟩
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

private theorem Board.ready_inner (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1) (hk : k < 16) :
    b.ready r c k := by
  refine ⟨hr, hc, by omega, ?_⟩
  simp only [link, show k ≠ 16 by omega, show k ≠ 17 by omega, show k ≠ 18 by omega, ↓reduceIte]
  exact Board.in_frame hr hc (d := ports k)
    (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hk)))

private theorem Board.ready_down (hr : r < b.m) (hc : c ≤ 2 * b.n + 1) : b.ready r c 16 := by
  refine ⟨hr.le, hc, by decide, List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega),
      List.mem_append_left _ (List.mem_append_right _ ?_)⟩⟩⟩
  simp [hr]

private theorem Board.ready_right (hr : r ≤ b.m) (hc : c < 2 * b.n + 1) (hk : k = 17 ∨ k = 18) :
    b.ready r c k := by
  refine ⟨hr, hc.le, by omega, List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), List.mem_append_right _ ?_⟩⟩⟩
  rcases hk with rfl | rfl <;> simp [hc]

private theorem Board.center_mem (h : b.ready r c k) :
    ((b.link r c k).1, b.atPos (82 + k) r c) ∈ b.first ∧
    ((b.link r c k).2, b.atPos (82 + k) r c) ∈ b.first := by
  obtain ⟨hr, hc, hk, he⟩ := h
  refine extend_mem (b.atPos_lt hr hc (by omega)) ?_ ?_ he
  · simp [b.coords_atPos hr hc]
  · simp [centerEdge, b.coords_atPos hr hc]

private theorem Board.positive_mem (h : b.ready r c k) (hs : b.negLink r c k = false) :
    ((b.link r c k).1, b.atPos (8 + k) r c) ∈ b.second ∧
    ((b.link r c k).2, b.atPos (8 + k) r c) ∈ b.second := by
  obtain ⟨hr, hc, hk, he⟩ := h
  refine extend_mem (b.atPos_lt hr hc (by omega)) ?_ ?_ (List.mem_append_left _ he)
  · rw [b.coords_atPos hr hc]; dsimp only; omega
  · have hx : 8 + k < 27 := by omega
    simp [pinEdge, b.coords_atPos hr hc, hx, hs]

private theorem Board.negative_mem (h : b.ready r c k) (hs : b.negLink r c k = true) :
    (((b.link r c k).1, b.atPos (8 + k) r c) ∈ b.second ∧
      (b.atPos (82 + k) r c, b.atPos (8 + k) r c) ∈ b.second) ∧
    (((b.link r c k).2, b.atPos (27 + k) r c) ∈ b.second ∧
      (b.atPos (82 + k) r c, b.atPos (27 + k) r c) ∈ b.second) := by
  obtain ⟨h₁, h₂⟩ := Board.center_mem h
  obtain ⟨hr, hc, hk, _⟩ := h
  constructor
  · refine extend_mem (b.atPos_lt hr hc (by omega)) ?_ ?_ h₁
    · rw [b.coords_atPos hr hc]; dsimp only; omega
    · have hx : 8 + k < 27 := by omega
      simp [pinEdge, b.coords_atPos hr hc, hx, hs]
  · refine extend_mem (b.atPos_lt hr hc (by omega)) ?_ ?_ h₂
    · rw [b.coords_atPos hr hc]; dsimp only; omega
    · have hx : ¬27 + k < 27 := by omega
      simp [pinEdge, b.coords_atPos hr hc, hx, hs]

private theorem Board.connector_mem (h : b.ready r c k) {w : ℤ}
    (hs : b.negLink r c k = decide (w < 0)) : ∀ e ∈ b.connector r c k w, b.holds e := by
  intro e he
  unfold connector at he
  dsimp only at he
  split at he
  next hw =>
    obtain ⟨hu, hv⟩ := Board.negative_mem h (by simp [hs, hw])
    obtain ⟨ha, hb⟩ := Board.center_mem h
    simp only [List.mem_append, List.mem_replicate] at he
    rcases he with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact ⟨_, hu.2, .inl rfl⟩
    · exact ⟨_, hv.2, .inl rfl⟩
    · exact ⟨_, List.mem_append_left _ ha, .inr rfl⟩
    · exact ⟨_, List.mem_append_left _ hb, .inr rfl⟩
  next =>
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp he
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ h.2.2.2), .inl rfl⟩

private theorem external_spokes : (0, 13) ∈ innerBars ∧ (1, 14) ∈ innerBars ∧
    (2, 20) ∈ innerBars ∧ (3, 24) ∈ innerBars := by decide +kernel

private theorem Board.from_frame {e : Edge} (he : e ∈ b.frame) : b.holds e :=
  ⟨e, List.mem_append_left _ (List.mem_append_left _ he), .inl rfl⟩

private theorem Board.spoke {s v : ℕ} (hr : r ≤ b.m) (hc : c ≤ 2 * b.n + 1)
    (h : (v, s) ∈ innerBars) : b.holds (b.point r c s, b.point r c v) :=
  ⟨_, List.mem_append_left _ (List.mem_append_left _ (Board.in_frame hr hc h)), .inr rfl⟩

private theorem Board.test_mem (h : b.ready r c k)
    (hk : k = 16 ∨ k = 17 ∨ k = 18) (hr : k = 16 → r < b.m) (hc : k ≠ 16 → c < 2 * b.n + 1) :
    ∀ e ∈ b.test r c k, b.holds e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := external_spokes
    rcases hk with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, show (17 : ℕ) ≠ 16 by decide,
        show (18 : ℕ) ≠ 16 by decide, show (18 : ℕ) ≠ 17 by decide, ↓reduceIte] at he <;>
      rcases he with rfl | rfl
    · exact Board.spoke h.1 h.2.1 h₃
    · exact Board.spoke (hr rfl) h.2.1 h₁
    · exact Board.spoke h.1 h.2.1 h₄
    · exact Board.spoke h.1 (hc (by decide)) h₂
    · exact Board.spoke h.1 h.2.1 h₁
    · exact Board.spoke h.1 (hc (by decide)) h₁
  · exact Board.connector_mem h (by rcases hk with rfl | rfl | rfl <;> rfl) e he

private def portOf (s : ℕ) :=
  (List.range 16).findIdx fun l => (ports l).1 == s || (ports l).2 == s

private theorem route_check : (List.range 8).all (fun v => (cyclePairs v).all fun d =>
    let s := d.1
    let k := portOf s
    decide (s = 13 ∨ s = 14 ∨ s = 20 ∨ s = 24 ∨
      (k < 16 ∧ ((ports k).1 = s ∧ (ports k).2 ≠ s ∨ (ports k).2 = s)))) = true := by
  decide +kernel

private theorem Board.satellite_mem (hr : i < b.m) (hc : j < 2 * b.n) {v : ℕ} {d : Edge}
    (hv : v < 8) (hd : d ∈ cyclePairs v) :
    (b.point i (j + 1) d.1, b.sat i j d.1) ∈ b.second := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp route_check v (List.mem_range.mpr hv)) d hd
  simp only [decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]
    simp only [sat, ↓reduceIte]
    by_cases hi : i = 0
    · subst i
      by_cases hj : j % 2 = 0
      · have h₁ := Board.ready_right (b := b) (r := 0) (c := j+1) (k := 18)
          (by omega) (by omega) (.inr rfl)
        simpa [hj] using (show (b.point 0 (j + 1) 13, b.atPos 26 0 (j + 1)) ∈ b.second from
          (Board.negative_mem h₁ rfl).1.1)
      · have h₂ := Board.ready_right (b := b) (r := 0) (c := j) (k := 18)
          (by omega) (by omega) (.inr rfl)
        simpa [hj] using (show (b.point 0 (j + 1) 13, b.atPos 45 0 j) ∈ b.second from
          (Board.negative_mem h₂ rfl).2.1)
    · have h₁ := Board.ready_down (b := b) (r := i - 1) (c := j+1) (by omega) (by omega)
      have he : (b.point (i - 1 + 1) (j + 1) 13, b.atPos 24 (i - 1) (j + 1)) ∈ b.second :=
        (Board.positive_mem h₁ rfl).2
      simpa [hi, Nat.sub_add_cancel (by omega : 1 ≤ i)] using he
  rcases h with h | h
  · rw [h]; exact (Board.positive_mem (Board.ready_right (k := 17) (r := i) (c := j)
      (b := b) hr.le (by omega) (.inl rfl)) rfl).2
  rcases h with h | h
  · rw [h]; exact (Board.positive_mem (Board.ready_down (c := j+1) hr (by omega)) rfl).1
  rcases h with h | ⟨hk, hp⟩
  · rw [h]; exact (Board.positive_mem (Board.ready_right (k := 17) (r := i) (c := j+1)
      (b := b) hr.le (by omega) (.inl rfl)) rfl).1
  let l := portOf d.1
  have h₁ := Board.ready_inner (r := i) (c := j+1) hr.le (by omega) hk
  have hex : d.1 ≠ 13 ∧ d.1 ≠ 14 ∧ d.1 ≠ 20 ∧ d.1 ≠ 24 := by
    have aux : (List.range 16).all (fun m => [(ports m).1, (ports m).2].all fun p =>
        decide (p ≠ 13 ∧ p ≠ 14 ∧ p ≠ 20 ∧ p ≠ 24)) = true := by decide +kernel
    apply of_decide_eq_true
    apply List.all_eq_true.mp (List.all_eq_true.mp aux l (List.mem_range.mpr hk))
    rcases hp with h | h
    · simp [l, h.1]
    · simp [l, h]
  rw [sat]
  simp only [hex.1, hex.2.1, hex.2.2.1, hex.2.2.2, ↓reduceIte]
  change (b.point i (j+1) d.1, b.atPos ((if decide (coeff (b.flag i j) l < 0) &&
    (ports l).2 == d.1 then 27 else 8) + l) i (j+1)) ∈ b.second
  have hlink : b.link i (j+1) l =
      (b.point i (j+1) (ports l).1, b.point i (j+1) (ports l).2) := by
    have : l < 16 := hk
    simp [link, show l ≠ 16 by omega, show l ≠ 17 by omega, show l ≠ 18 by omega]
  have heq : b.negLink i (j+1) l = decide (coeff (b.flag i j) l < 0) := by
    simp [negLink, show l < 16 from hk]
  by_cases hn : coeff (b.flag i j) l < 0
  · obtain ⟨hx, hy⟩ := Board.negative_mem h₁ (heq.trans (decide_eq_true hn))
    rw [show portOf d.1 = l from rfl, hlink] at hx hy
    rcases hp with ⟨h, h'⟩ | h
    · simpa [l, hn, h, h'] using hx.1
    · simpa [l, hn, h] using hy.1
  · obtain ⟨hx, hy⟩ := Board.positive_mem h₁ (heq.trans (decide_eq_false hn))
    rw [show portOf d.1 = l from rfl, hlink] at hx hy
    simp only [decide_eq_false hn, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hp with h | h
    · rw [show (ports l).1 = d.1 from h.1] at hx
      exact hx
    · rw [show (ports l).2 = d.1 from h] at hy
      exact hy

private theorem Board.covered (b : Board) :
    ∀ e ∈ b.edges, ∃ d ∈ b.second, Same e d := by
  intro e he
  change b.holds e
  simp only [edges, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with ((⟨i, hi, j, hj, he⟩ | ⟨i, hi, he⟩) | ⟨i, hi, j, hj, he⟩) | ⟨k, hk, he⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
      obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp he
      have h₁ : (v, d.1) ∈ innerBars := List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨v, hv, List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_self⟩⟩)
      have h₂ : d ∈ innerBars := List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨v, hv, List.mem_flatMap.mpr ⟨d, hd, by simp⟩⟩)
      simp only [List.mem_append, List.mem_replicate] at he
      rcases he with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩)
      · exact Board.spoke hi.le (by omega) h₁
      · exact ⟨_, Board.satellite_mem hi hj (List.mem_range.mp hv) hd, .inl rfl⟩
      · exact Board.from_frame (Board.in_frame hi.le (by omega) h₂)
    · obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp he
      rw [List.mem_range] at hk
      exact Board.connector_mem (Board.ready_inner (c := j + 1) hi.le (by omega) hk)
        (by simp [negLink, hk]) e he
  · rcases he with he | ⟨j, hj, he⟩
    · simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨_, (Board.positive_mem (Board.ready_right (b := b) (r := i) (c := 0)
          (k := 17) hi.le (by omega) (.inl rfl)) rfl).2, .inl rfl⟩
      · exact Board.spoke hi.le (by omega) external_spokes.2.2.2
    · exact Board.test_mem (Board.ready_right (k := 17) (c := j + 1) hi.le (by omega) (.inl rfl))
        (.inr (.inl rfl)) (by omega) (by omega) e he
  · exact Board.test_mem (Board.ready_down (b := b) (r := i) (c := j+1) (by omega) (by omega))
      (.inl rfl) (by omega) (by omega) e he
  · exact Board.test_mem (Board.ready_right (b := b) (r := 0) (c := 2*k+1) (k := 18)
      (by omega) (by omega) (.inr rfl)) (.inr (.inr rfl)) (by omega) (by omega) e he

/-- For any bound, the board edges admit a drawing injective on vertex indices below that
bound, with distinct endpoints on each edge and affine separation of distinct unoriented edges. -/
theorem Board.drawable (b : Board) : Drawable b.edges :=
  b.second_spec.1.restrict (b.covered)

/-- Each board edge has distinct endpoints, both numbered below `b.area * 101`. -/
theorem Board.endpoints (b : Board) :
    ∀ e ∈ b.edges, e.1 < b.area * 101 ∧ e.2 < b.area * 101 ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨_, _, h, _⟩ := b.drawable 0
  have hne := fun (eq : e.1 = e.2) => h e he (congrArg _ eq)
  obtain ⟨d, hd, hs⟩ := b.covered e he
  obtain ⟨h₁, h₂⟩ := b.second_spec.2 d hd
  rcases hs with rfl | rfl
  · exact ⟨h₁, h₂, hne⟩
  · exact ⟨h₂, h₁, hne⟩

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
