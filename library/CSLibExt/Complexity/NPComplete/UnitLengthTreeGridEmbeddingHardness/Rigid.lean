/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Tree
import MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarTopology

/-!
# Saturated centers force straight arms in the square lattice
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb

open Vertex

namespace Drawing

open StatMech.Lattice

variable {t : Table} (d : Drawing t)

/-- Every grid neighbor of the image of `u` is occupied by a valid vertex in `vs`. -/
def Full (u : Vertex) (vs : List Vertex) : Prop :=
  ∀ p, Step (d.pos u) p → ∃ v ∈ vs, t.Valid v ∧ d.pos v = p

private theorem fill {u : Vertex} {vs : List Vertex} (hn : vs.Nodup) (hl : vs.length = 4)
    (h : ∀ v ∈ vs, t.Valid v ∧ Step (d.pos u) (d.pos v)) : d.Full u vs := by
  classical
  let f (p : Point) : Site 2 := ![p.1, p.2]
  have hf : Function.Injective f :=
    fun _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have hm {p : Point} (hp : Step (d.pos u) p) :
      f p ∈ candFinset 2 (f (d.pos u)) := by
    apply mem_candFinset_of_adj
    rw [hypercubicLattice_adj, Fin.sum_univ_two]
    exact hp
  have he : (vs.map (f ∘ d.pos)).toFinset = candFinset 2 (f (d.pos u)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact hm (h v hv).2
    · have hd := hn.map_on (f := f ∘ d.pos) fun a ha b hb e =>
        d.inj (h a ha).1 (h b hb).1 (hf e)
      rw [card_candFinset, List.toFinset_card_of_nodup hd, List.length_map, hl]
  intro p hp
  have hh := hm hp
  rw [← he, List.mem_toFinset, List.mem_map] at hh
  obtain ⟨v, hv, eq⟩ := hh
  exact ⟨v, hv, (h v hv).1, hf eq⟩

/-- In a drawing, suppose the neighbor lists at `u` and `v` cover all four grid
neighbors of their respective images and can intersect only at `w`. If the image of `w` is
one step from both images, it is their midpoint. -/
theorem midpoint {u v w : Vertex} {us vs : List Vertex}
    (hu : d.Full u us) (hv : d.Full v vs)
    (h : ∀ z ∈ us, z ∈ vs → z = w)
    (ha : Step (d.pos u) (d.pos w)) (hb : Step (d.pos w) (d.pos v)) :
    d.pos v = (2 * (d.pos w).1 - (d.pos u).1, 2 * (d.pos w).2 - (d.pos u).2) := by
  let p : Point := ((d.pos u).1 + (d.pos v).1 - (d.pos w).1,
    (d.pos u).2 + (d.pos v).2 - (d.pos w).2)
  unfold Step at ha hb
  obtain ⟨a, hau, hva, ea⟩ := hu p (by simp only [Step, p]; omega)
  obtain ⟨b, hbv, hvb, eb⟩ := hv p (by simp only [Step, p]; omega)
  have e := d.inj hva hvb (ea.trans eb.symm)
  subst b
  rw [h a hau hbv] at ea
  simp only [p, Prod.ext_iff] at ea ⊢
  omega

private theorem bar_step {x : ℕ} (hx : x ≤ t.width) :
    Step (d.pos (bar x)) (d.pos (bar (x + 1))) := by
  exact (d.step (v := bar (x + 1)) (by simp only [Table.Valid]; omega) (by simp)).symm

private theorem tooth_step {x : ℕ} (hx : x < t.width) (b : Bool) :
    Step (d.pos (bar (x + 1))) (d.pos (tooth x b)) :=
  (d.step (v := tooth x b) hx (by simp)).symm

private theorem bar_full {x : ℕ} (hx : x < t.width) :
    d.Full (bar (x + 1)) [bar x, bar (x + 2), tooth x false, tooth x true] := by
  apply d.fill (by simp) rfl
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨by simp only [Table.Valid]; omega, (d.bar_step hx.le).symm⟩
  · exact ⟨by simp only [Table.Valid]; omega, d.bar_step hx⟩
  · exact ⟨hx, d.tooth_step hx _⟩
  · exact ⟨hx, d.tooth_step hx _⟩

private theorem hub_step {i r : ℕ} (hi : i < t.cols) (b : Bool) (hr : r < t.m + 2) :
    Step (d.pos (hub i b r)) (d.pos (hub i b (r + 1))) :=
  (d.step (v := hub i b (r + 1)) ⟨hi, by omega⟩ (by simp)).symm

/-- In any drawing, for `i < t.cols` and `r < t.m + 2`, hub `r` on either arm of station `i`
lies one grid step from each of its two leaves. -/
theorem leaf_step {i r : ℕ} (hi : i < t.cols) (b : Bool) (hr : r < t.m + 2) (s : Bool) :
    Step (d.pos (hub i b r)) (d.pos (leaf i b r s)) :=
  (d.step (v := leaf i b r s) ⟨hi, hr⟩ (by simp)).symm

/-- In any drawing, for `i < t.cols` and `r < t.m + 2`, the parent, next hub and two leaves
of hub `r` on either arm of station `i` occupy all four grid neighbors of that hub. -/
theorem hub_full {i r : ℕ} (hi : i < t.cols) (b : Bool) (hr : r < t.m + 2) :
    d.Full (hub i b r) [t.parent (hub i b r), hub i b (r + 1),
      leaf i b r false, leaf i b r true] := by
  apply d.fill (by cases r <;> simp [Table.parent]; omega) rfl
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have h : t.Valid (hub i b r) := ⟨hi, by omega⟩
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨t.parent_valid h, d.step h (by simp)⟩
  · exact ⟨⟨hi, by omega⟩, d.hub_step hi b hr⟩
  · exact ⟨⟨hi, hr⟩, d.leaf_step hi b hr _⟩
  · exact ⟨⟨hi, hr⟩, d.leaf_step hi b hr _⟩

include d in
/-- If the tree has a drawing, it has one with the first two backbone centers
at (0, 0) and (1, 0). -/
theorem normalize : ∃ e : Drawing t, e.pos (bar 1) = (0, 0) ∧ e.pos (bar 2) = (1, 0) := by
  let a := d.pos (bar 1)
  let b := d.pos (bar 2)
  have h : Step a b := d.bar_step (by unfold Table.width Table.start; omega)
  suffices ∃ f : Point → Point, Function.Injective f ∧ (∀ p q, Step p q → Step (f p) (f q)) ∧
      f a = (0, 0) ∧ f b = (1, 0) by
    obtain ⟨f, hi, hs, ha, hb⟩ := this
    exact ⟨⟨f ∘ d.pos, fun hu hv e => d.inj hu hv (hi e),
      fun hv hn => hs _ _ (d.step hv hn)⟩, ha, hb⟩
  unfold Step at h
  have hh : b.1 = a.1 + 1 ∨ b.1 = a.1 - 1 ∨ b.2 = a.2 + 1 ∨ b.2 = a.2 - 1 := by omega
  rcases hh with h' | h' | h' | h'
  · refine ⟨fun p => (p.1 - a.1, p.2 - a.2), ?_⟩
    simp only [Function.Injective, Step, Prod.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  · refine ⟨fun p => (a.1 - p.1, p.2 - a.2), ?_⟩
    simp only [Function.Injective, Step, Prod.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  · refine ⟨fun p => (p.2 - a.2, p.1 - a.1), ?_⟩
    simp only [Function.Injective, Step, Prod.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  · refine ⟨fun p => (a.2 - p.2, p.1 - a.1), ?_⟩
    simp only [Function.Injective, Step, Prod.ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

/-- If the first two backbone centers of a drawing are at (0, 0) and (1, 0),
then center `x` is at (x, 0) for every natural `x` below the backbone width. -/
theorem centers (ha : d.pos (bar 1) = (0, 0)) (hb : d.pos (bar 2) = (1, 0))
    (x : ℕ) (hx : x < t.width) : d.pos (bar (x + 1)) = ((x : ℤ), 0) := by
  induction x using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more x h₁ h₂ =>
    have hm := d.midpoint (w := bar (x + 2)) (d.bar_full (x := x) (by omega)) (d.bar_full hx)
      (by simp; grind) (d.bar_step (by omega)) (d.bar_step (by omega))
    rw [hm, h₁ (by omega), h₂ (by omega)]
    simp only [Prod.mk.injEq]
    omega

/-- Every backbone center `x` below the width lies at (x, 0) in this drawing. -/
def Level : Prop :=
  ∀ x < t.width, d.pos (bar (x + 1)) = ((x : ℤ), 0)

private theorem vertical (h : d.Level) {i : ℕ} (hi : i < t.cols) (b : Bool) :
    d.pos (tooth (station i) b) = ((station i : ℤ), 1) ∨
      d.pos (tooth (station i) b) = ((station i : ℤ), -1) := by
  let x := station i
  have hs : x + 2 < t.width := by
    unfold Table.width
    exact lt_of_lt_of_le (t.station_lt hi) (Nat.le_add_right _ _)
  have hx : 0 < x := by unfold x station; omega
  have ha := d.tooth_step (x := x) (by omega) b
  have hne (k : ℕ) (hk : k < t.width) :
      d.pos (tooth x b) ≠ ((k : ℤ), 0) := by
    rw [← h k hk]
    intro e
    have he := d.inj (u := tooth x b) (v := bar (k+1)) (by change x < t.width; omega)
      (by simp only [Table.Valid]; omega) e
    cases he
  have hl := hne (x - 1) (by omega)
  have hr := hne (x + 1) (by omega)
  rw [h x (by omega)] at ha
  change d.pos (tooth x b) = ((x : ℤ), 1) ∨ d.pos (tooth x b) = ((x : ℤ), -1)
  simp only [Step, ne_eq, Prod.ext_iff] at hl hr ha ⊢
  omega

include d in
/-- Given any drawing, there is a level drawing in which the false tooth
of the dummy station lies one unit above its center. -/
theorem orient : ∃ e : Drawing t, e.Level ∧
    e.pos (tooth (station (t.n + 1)) false) = ((station (t.n + 1) : ℤ), 1) := by
  obtain ⟨e, ha, hb⟩ := d.normalize
  have hl : e.Level := e.centers ha hb
  rcases e.vertical hl (i := t.n + 1) (by unfold Table.cols; omega) false with h | h
  · exact ⟨e, hl, h⟩
  let f (v : Vertex) : Point := ((e.pos v).1, -(e.pos v).2)
  have hf {u v : Vertex} (hu : t.Valid u) (hv : t.Valid v) (he : f u = f v) : u = v :=
    e.inj hu hv (by simpa [f, Prod.ext_iff] using he)
  have hs {v : Vertex} (hv : t.Valid v) (hne : v ≠ bar 0) : Step (f v) (f (t.parent v)) := by
    have := e.step hv hne
    simp only [Step, f] at this ⊢
    omega
  refine ⟨⟨f, hf, hs⟩, ?_, ?_⟩
  · intro x hx
    simp [f, hl x hx]
  · simp [f, h]

/-- In a level drawing, every station `i < t.cols` has a tooth one unit above its center. -/
theorem upper (h : d.Level) {i : ℕ} (hi : i < t.cols) :
    ∃ b, d.pos (tooth (station i) b) = ((station i : ℤ), 1) := by
  rcases d.vertical h hi false with he | he
  · exact ⟨false, he⟩
  rcases d.vertical h hi true with he' | he'
  · exact ⟨true, he'⟩
  have hx : station i < t.width := by
    have := t.station_lt hi
    unfold Table.width
    omega
  have eq := d.inj (u := tooth (station i) false) (v := tooth (station i) true)
    hx hx (he.trans he'.symm)
  cases eq

private theorem no_common {i x : ℕ} (hi : i < t.cols) (b : Bool) (hx : x < t.width)
    (p : Point) (h₁ : Step (d.pos (bar (x + 1))) p) (h₂ : Step (d.pos (hub i b 1)) p) :
    False := by
  obtain ⟨u, hu, hv, he⟩ := d.bar_full hx p h₁
  obtain ⟨v, h, hw, he'⟩ := d.hub_full hi b (r := 1) (by omega) p h₂
  have := d.inj hv hw (he.trans he'.symm)
  subst v
  simp only [Table.parent, List.mem_cons, List.not_mem_nil, or_false] at hu h
  grind

/-- In a level drawing, take a station `i` below the station count and an arm
whose tooth is one unit above its center. For every `r < t.m + 2`, hub `r` of that arm is
`r + 2` units above the center. -/
theorem rod (h : d.Level) {i : ℕ} (hi : i < t.cols) {b : Bool}
    (hb : d.pos (tooth (station i) b) = ((station i : ℤ), 1)) (r : ℕ) (hr : r < t.m + 2) :
    d.pos (hub i b r) = ((station i : ℤ), (r : ℤ) + 2) := by
  let x := station i
  have hw : x + 2 < t.width := lt_of_lt_of_le (t.station_lt hi) (Nat.le_add_right _ _)
  have hx : 0 < x := by unfold x station; omega
  have h₀ : d.pos (hub i b 0) = ((x : ℤ), 2) := by
    have hm := d.midpoint (w := tooth x b) (d.bar_full (x := x) (by omega))
      (d.hub_full hi b (r := 0) (by omega))
      (by simp only [Table.parent, List.mem_cons, List.not_mem_nil, or_false]; grind)
      (d.tooth_step (by omega) b) (d.step (v := hub i b 0) ⟨hi, by omega⟩ (by simp)).symm
    rw [hm, h x (by omega)]
    change d.pos (tooth x b) = _ at hb
    rw [hb]
    simp only [Prod.mk.injEq, x]
    omega
  change d.pos (hub i b r) = ((x : ℤ), (r : ℤ) + 2)
  induction r using Nat.twoStepInduction with
  | zero => exact h₀
  | one =>
    have he := d.hub_step hi b (r := 0) (by omega)
    rw [h₀] at he
    simp only [Step, Nat.zero_add] at he
    have hy : (d.pos (hub i b 1)).2 ≠ 2 := by
      intro ey
      let k := (d.pos (hub i b 1)).1.toNat
      have hk : k < t.width := by unfold k; omega
      apply d.no_common hi b hk ((k : ℤ), 1)
      · rw [h k hk]; unfold Step; simp
      · simp only [Step, k]; omega
    have hn : d.pos (hub i b 1) ≠ ((x : ℤ), 1) := by
      intro e
      cases d.inj (u := hub i b 1) (v := tooth x b) ⟨hi, by omega⟩
        (by change x < t.width; omega) (e.trans hb.symm)
    simp only [ne_eq, Prod.ext_iff] at hn ⊢
    omega
  | more r h₁ h₂ =>
    have hm := d.midpoint (w := hub i b (r + 1)) (d.hub_full hi b (r := r) (by omega))
      (d.hub_full hi b hr)
      (by cases r <;> simp only [Table.parent, List.mem_cons, List.not_mem_nil, or_false] <;> grind)
      (d.hub_step hi b (by omega)) (d.hub_step hi b (by omega))
    rw [hm, h₁ (by omega), h₂ (by omega)]
    simp only [Prod.mk.injEq]
    omega

end Drawing
end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding.Comb
