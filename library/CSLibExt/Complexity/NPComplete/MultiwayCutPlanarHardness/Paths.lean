/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Labels
public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Attachments

/-! # Subdivision of every edge occurrence -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open MultiwayCut (MultiwayCutInstance MultiwayCutFeasible)

/-- The middle of path `j` is vertex `n+j`. The terminals are the first `t` vertices. -/
def subdivide (n t k : ℕ) (es : List Edge) : MultiwayCutInstance :=
  (n + es.length, forks (es.mapIdx fun j e => (n + j, e)), List.range t, k)

private theorem cut_iff (f : ℕ → ℕ) (es : List Edge) (k : ℕ) :
    (¬ ∃ cut : List Edge, cut.Sublist es ∧ cut.length = k + 1 ∧ ∀ e ∈ cut, f e.1 ≠ f e.2) ↔
    charge f es ≤ k := by
  let p := fun e : Edge => f e.1 != f e.2
  constructor
  · intro h
    by_contra! hlt
    refine h ⟨(es.filter p).take (k + 1), (List.take_sublist _ _).trans List.filter_sublist,
      by rw [List.length_take, min_eq_left hlt], fun e he => ?_⟩
    simpa [p] using (List.mem_filter.mp (List.mem_of_mem_take he)).2
  · rintro h ⟨cut, hc, hl, ha⟩
    have he : cut.filter p = cut := List.filter_eq_self.mpr (by simpa [p] using ha)
    have hle := (hc.filter p).length_le
    rw [he, hl] at hle
    exact Nat.not_succ_le_self k (hle.trans h)

private theorem charge_congr {f g : ℕ → ℕ} {es : List Edge}
    (h : ∀ e ∈ es, f e.1 = g e.1 ∧ f e.2 = g e.2) : charge f es = charge g es := by
  unfold charge
  congr 1
  apply List.filter_congr
  intro e he
  rw [(h _ he).1, (h _ he).2]

private theorem feasible_iff {n t k : ℕ} {es : List Edge} (ht : 0 < t) (htn : t ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MultiwayCutFeasible (n, es, List.range t, k) ↔ ∃ f, Pinned t f ∧ charge f es ≤ k := by
  simp only [MultiwayCutFeasible, List.length_range, max_eq_left (show 1 ≤ t from ht)]
  have idx (j) (hj : j < t) : (List.range t).getD j 0 = j := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_range]
  constructor
  · rintro ⟨a, _, ha, hp, hc⟩
    let f := fun i => if i < n then a.getD i 0 else 0
    have agree (i) (hi : i < n) : f i = a.getD i 0 := by simp [f, hi]
    refine ⟨f, ⟨fun i => ?_, fun j hj => ?_⟩, ?_⟩
    · unfold f; split
      · exact ha i ‹_›
      · exact ht
    · rw [agree _ (hj.trans_le htn)]
      simpa only [idx _ hj] using hp j hj
    · rw [charge_congr (g := fun i => a.getD i 0)
        (fun e h => ⟨agree _ (he e h).1, agree _ (he e h).2⟩)]
      exact (cut_iff _ _ _).mp hc
  · rintro ⟨f, ⟨hf, hp⟩, hc⟩
    let a := List.ofFn fun i : Fin n => f i.val
    have agree (i) (hi : i < n) : a.getD i 0 = f i := by
      simp only [a, List.getD_eq_getElem _ _ (by simp [hi] : i < a.length), List.getElem_ofFn]
    refine ⟨a, List.length_ofFn, fun i hi => ?_, fun j hj => ?_, ?_⟩
    · rw [agree _ hi]; exact hf i
    · rw [idx j hj, agree _ (hj.trans_le htn), hp j hj]
    · apply (cut_iff (fun i => a.getD i 0) _ _).mpr
      rw [charge_congr (g := f) (fun e h => ⟨agree _ (he e h).1, agree _ (he e h).2⟩)]
      exact hc

private theorem charge_forks (f : ℕ → ℕ) (fs : List (ℕ × Edge)) :
    charge f (fs.map Prod.snd) ≤ charge f (forks fs) ∧
    ((∀ d ∈ fs, f d.1 = f d.2.1) → charge f (forks fs) = charge f (fs.map Prod.snd)) := by
  induction fs with
  | nil => simp [charge, forks]
  | cons d ds ih =>
    have add : charge f (forks (d :: ds)) =
        charge f [(d.2.1, d.1), (d.2.2, d.1)] + charge f (forks ds) := by
      rw [forks, List.flatMap_cons, charge, List.filter_append, List.length_append]
      rfl
    have add' : charge f ((d :: ds).map Prod.snd) =
        charge f [d.2] + charge f (ds.map Prod.snd) := by
      rw [List.map_cons, ← List.singleton_append, charge, List.filter_append, List.length_append]
      rfl
    rw [add, add']
    constructor
    · apply Nat.add_le_add _ ih.1
      by_cases h : f d.2.1 = f d.2.2
      · simp [charge, h]
      by_cases h' : f d.2.1 = f d.1
      · simp [charge, ← h', h, Ne.symm h]
      · simp [charge, h, h']
    · intro h
      rw [ih.2 (fun e he => h e (List.mem_cons_of_mem _ he))]
      by_cases he : f d.2.1 = f d.2.2
      · simp [charge, h d List.mem_cons_self, he]
      · simp [charge, h d List.mem_cons_self, he, Ne.symm he]

private theorem branches_spec (n : ℕ) (es : List Edge) :
    let fs := es.mapIdx fun j e => (n + j, e)
    (fs.map Prod.fst).Nodup ∧ fs.map Prod.snd = es ∧
    ∀ d ∈ fs, n ≤ d.1 ∧ d.1 < n + es.length ∧ d.2 ∈ es := by
  dsimp only
  refine ⟨List.nodup_iff_injective_get.mpr ?_, ?_, ?_⟩
  · intro i j he
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_mapIdx, Nat.add_left_cancel_iff]
      at he
    exact Fin.ext he
  · apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map, List.getElem_mapIdx]
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hd
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hj _, List.getElem_mem hj⟩

private theorem simple_forks {n N : ℕ} {fs : List (ℕ × Edge)} (hn : (fs.map Prod.fst).Nodup)
    (hs : ∀ d ∈ fs, n ≤ d.1 ∧ d.1 < N ∧ d.2.1 < n ∧ d.2.2 < n ∧ d.2.1 ≠ d.2.2) :
    (forks fs).Nodup ∧ ∀ e ∈ forks fs, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ forks fs := by
  have bounds (e) (he : e ∈ forks fs) : e.1 < n ∧ n ≤ e.2 ∧ e.2 < N := by
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp he
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hs d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨h₃, h₁, h₂⟩
    · exact ⟨h₄, h₁, h₂⟩
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro d hd; simp [(hs d hd).2.2.2.2]
    · rw [List.Nodup, List.pairwise_map] at hn
      apply hn.imp
      intro a b hab e ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> exact hab (congrArg Prod.snd hb)
  · intro e he
    obtain ⟨ha, hb, hc⟩ := bounds e he
    exact ⟨by omega, hc, by omega, fun h => (not_lt.mpr hb) (bounds _ h).1⟩

/-- Suppose `0 < t ≤ n` and `0 < k`. For a drawable edge list with distinct endpoints below `n`
on each edge, subdividing each occurrence with a fresh vertex gives a well-formed planar
instance. It is feasible exactly when a labeling pinned to the first `t` vertices has charge at
most `k` on the original list. -/
theorem subdivide_spec {n t k : ℕ} {es : List Edge} (ht : 0 < t) (htn : t ≤ n) (hk : 0 < k)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hd : Drawable es) :
    WellFormed (subdivide n t k es) ∧
    (MultiwayCutFeasible (subdivide n t k es) ↔ ∃ f, Pinned t f ∧ charge f es ≤ k) := by
  let fs := es.mapIdx fun j e => (n + j, e)
  obtain ⟨hn, hm, hs⟩ := branches_spec n es
  have hb (d) (h : d ∈ fs) := he _ (hs d h).2.2
  obtain ⟨hnd, hh⟩ := simple_forks (n := n) (N := n + es.length) hn
    (fun d h => ⟨(hs d h).1, (hs d h).2.1, hb d h⟩)
  have draw : Drawable (forks fs) := by
    apply (hd.forks fs hn ?_ (fun d h => ⟨_, (hs d h).2.2, .inl rfl⟩)).restrict
    · exact fun a ha => ⟨a, List.mem_append_right _ ha, .inl rfl⟩
    · intro d h e he'
      have := (hs d h).1
      have := he e he'
      omega
  refine ⟨⟨⟨hnd, hh, List.nodup_range, fun i hi => ?_⟩, draw.planar, hk⟩, ?_⟩
  · exact (List.mem_range.mp hi).trans_le (htn.trans (Nat.le_add_right ..))
  rw [subdivide, feasible_iff ht (htn.trans (Nat.le_add_right ..))
    (fun e h => ⟨(hh e h).1, (hh e h).2.1⟩)]
  constructor
  · rintro ⟨f, hp, hc⟩
    have hl := (charge_forks f fs).1
    rw [show fs.map Prod.snd = es from hm] at hl
    exact ⟨f, hp, hl.trans hc⟩
  · rintro ⟨f, hp, hc⟩
    let g := fun i => if i < n then f i else f (es.getD (i - n) (0, 0)).1
    have hag (i) (hi : i < n) : g i = f i := by simp [g, hi]
    have middle : ∀ d ∈ fs, g d.1 = g d.2.1 := by
      intro d hd
      rw [hag _ (hb _ hd).1]
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hd
      simp [g, List.getElem?_eq_getElem hj]
    refine ⟨g, ⟨fun i => ?_, fun j hj => (hag _ (hj.trans_le htn)).trans (hp.2 _ hj)⟩, ?_⟩
    · unfold g; split <;> apply hp.1
    · rw [(charge_forks g fs).2 middle, show fs.map Prod.snd = es from hm,
        charge_congr (g := f) (fun e h => ⟨hag _ (he e h).1, hag _ (he e h).2.1⟩)]
      exact hc

/-- The subdivided instance with 46 terminal layers. For positive dimensions it is a
well-formed planar instance whose feasible cuts correspond to satisfiable wiring constraints. -/
def Board.output (b : Board) : MultiwayCutInstance :=
  subdivide (b.area * 101) (b.area * 46) b.budget b.edges

/-- For a board with positive row and variable counts, the output is well formed and feasible
for planar multiway cut exactly when the board admits a wiring. -/
theorem Board.correct (b : Board) (hm : 0 < b.m) (hn : 0 < b.n) :
    (WellFormed b.output ∧ MultiwayCutFeasible b.output) ↔ ∃ x, Wired b x := by
  have ha : 0 < b.area := Nat.mul_pos (by omega) (by omega)
  have hk : 0 < b.budget := by unfold budget; omega
  obtain ⟨hw, hf⟩ := subdivide_spec (n := b.area * 101) (by omega : 0 < b.area * 46) (by omega) hk
    b.endpoints b.drawable
  rw [output, and_iff_right hw, hf]
  exact ⟨fun ⟨_, hp, hc⟩ => b.sound hm hn hp hc, fun ⟨_, h⟩ => b.complete hm hn h⟩

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
