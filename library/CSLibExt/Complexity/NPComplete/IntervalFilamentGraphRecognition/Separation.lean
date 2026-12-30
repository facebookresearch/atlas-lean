/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognitionDefs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Two copies force separation of the markers

If a loopless directed graph has an interval filament representation of its two-copy
graph, then it admits a split. In at least one copy the marker intervals are pairwise
disjoint. Their positions relative to the origin marker give the sides and ranks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open Set

variable {X : Type}

/-- There exist a side assignment `s : X → Bool` and a rank `r : X → ℝ` such that
`r x < r y` for every arc from `x` to `y` with `s x = s y`. -/
@[expose] public def Split (D : X → X → Prop) : Prop :=
  ∃ (s : X → Bool) (r : X → ℝ), ∀ x y, D x y → s x = s y → r x < r y

/-- The vertices in the two copies. `none` indexes the origin in each copy. -/
public inductive Node (X : Type) where
  | mark (i : Bool) (y : Option X)
  | path (i : Bool) (x : X)
  | exit (i : Bool) (y : Option X)

open Node

/-- Allowed contacts before excluding self-pairs. In a copy the markers are independent,
the paths form a clique, and the only markers each path meets are the origin and its
own marker. The two cores have no mutual contacts. Escapes form a clique and meet the opposite
core. In their own core they meet only the matching marker among markers, and an escape
at `some y` misses a path at `x` precisely for an arc from `x` to `y`. The origin escape
meets every path. -/
@[expose] public def Link (D : X → X → Prop) : Node X → Node X → Prop
  | mark _ _, mark _ _ => False
  | path i x, mark j y | mark j y, path i x => i = j ∧ (y = none ∨ y = some x)
  | path i _, path j _ => i = j
  | exit i y, mark j z | mark j z, exit i y => i ≠ j ∨ y = z
  | exit i y, path j x | path j x, exit i y => i ≠ j ∨ ∀ z, y = some z → ¬D x z
  | exit _ _, exit _ _ => True

/-- The graph of allowed contacts between distinct vertices. -/
@[expose] public def net (D : X → X → Prop) : SimpleGraph (Node X) where
  Adj u v := u ≠ v ∧ Link D u v
  symm := by
    constructor
    rintro u v ⟨h, e⟩
    refine ⟨h.symm, ?_⟩
    cases u <;> cases v <;> simp only [Link] at * <;> first | exact e | exact e.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

section

variable {V : Type} {G : SimpleGraph V} {a b : V → ℝ} {f : V → ℝ → ℝ}

private def Under (a b : V → ℝ) (f : V → ℝ → ℝ) (v u : V) : Prop :=
  a u < a v ∧ b v < b u ∧ ∀ t ∈ Icc (a v) (b v), f v t < f u t

private theorem under_of_point (H : IsIntervalFilamentRepresentation G a b f) {u v : V}
    (hne : v ≠ u) (hno : ¬G.Adj v u) {x : ℝ} (hv : x ∈ Icc (a v) (b v))
    (hu : x ∈ Icc (a u) (b u)) (h : f v x < f u x) : Under a b f v u := by
  have hlt : ∀ z ∈ Icc (a v) (b v) ∩ Icc (a u) (b u), f v z < f u z := by
    intro z hz
    by_contra! hge
    have hc : IsPreconnected (Icc (a v) (b v) ∩ Icc (a u) (b u)) := by
      rw [Icc_inter_Icc]
      exact isPreconnected_Icc
    exact hno ((H.2 v u hne).mpr (hc.intermediate_value₂ ⟨hv, hu⟩ hz
      ((H.1 v).2.1.mono inter_subset_left) ((H.1 u).2.1.mono inter_subset_right) h.le hge))
  have ha : a u < a v := by
    by_contra! hh
    have hz : a u ∈ Icc (a v) (b v) := ⟨hh, hu.1.trans hv.2⟩
    have hk := hlt (a u) ⟨hz, left_mem_Icc.mpr (H.1 u).1.le⟩
    rw [(H.1 u).2.2.2.1] at hk
    exact hk.not_ge ((H.1 v).2.2.1 _ hz)
  have hb : b v < b u := by
    by_contra! hh
    have hz : b u ∈ Icc (a v) (b v) := ⟨hv.1.trans hu.2, hh⟩
    have hk := hlt (b u) ⟨hz, right_mem_Icc.mpr (H.1 u).1.le⟩
    rw [(H.1 u).2.2.2.2] at hk
    exact hk.not_ge ((H.1 v).2.2.1 _ hz)
  exact ⟨ha, hb, fun z hz => hlt _ ⟨hz, Icc_subset_Icc ha.le hb.le hz⟩⟩

private theorem propagate (H : IsIntervalFilamentRepresentation G a b f) {u v w : V}
    (hs : Under a b f v u) (h : G.Adj v w) (hne : w ≠ u) (hno : ¬G.Adj w u) :
    Under a b f w u := by
  obtain ⟨x, hx, he⟩ := (H.2 v w h.ne).mp h
  exact under_of_point H hne hno hx.2 (Icc_subset_Icc hs.1.le hs.2.1.le hx.1)
    (he ▸ hs.2.2 _ hx.1)

private theorem separate (H : IsIntervalFilamentRepresentation G a b f) {u v : V}
    (hne : v ≠ u) (hno : ¬G.Adj v u) (h : ¬Under a b f v u) (k : ¬Under a b f u v) :
    b u < a v ∨ b v < a u := by
  by_contra! hn
  let t := max (a v) (a u)
  have hv : t ∈ Icc (a v) (b v) := ⟨le_max_left .., max_le (H.1 v).1.le hn.2⟩
  have hu : t ∈ Icc (a u) (b u) := ⟨le_max_right .., max_le hn.1 (H.1 u).1.le⟩
  rcases lt_trichotomy (f v t) (f u t) with hl | he | hg
  · exact h (under_of_point H hne hno hv hu hl)
  · exact hno ((H.2 v u hne).mpr ⟨t, ⟨hv, hu⟩, he⟩)
  · exact k (under_of_point H hne.symm (fun e => hno e.symm) hu hv hg)

end

private def Core (i : Bool) : Node X → Prop
  | mark j _ | path j _ => j = i
  | exit _ _ => False

variable {D : X → X → Prop} {a b : Node X → ℝ} {f : Node X → ℝ → ℝ}

private theorem free_core (H : IsIntervalFilamentRepresentation (net D) a b f) :
    ∃ i, ∀ y u, Core i u → ¬(net D).Adj (exit i y) u → ¬Under a b f (mark i y) u := by
  by_contra! h
  -- A container in one core strictly contains every filament of the other core.
  have cross (i : Bool) : ∃ u, Core i u ∧ ∀ w, Core (!i) w → a u < a w := by
    obtain ⟨y, u, hu, hno, hs⟩ := h i
    have he : Under a b f (exit i y) u := propagate H hs ⟨by simp, Or.inr rfl⟩
      (by rintro rfl; exact hu) hno
    refine ⟨u, hu, fun w hw => ?_⟩
    have hadj : (net D).Adj (exit i y) w := by
      cases w <;> simp only [Core] at hw <;> simp [net, Link, hw]
    have hn : w ≠ u ∧ ¬(net D).Adj w u := by
      cases w <;> cases u <;> simp_all [Core, net, Link]
    exact (propagate H he hadj hn.1 hn.2).1
  obtain ⟨u, hu, h₁⟩ := cross false
  obtain ⟨v, hv, h₂⟩ := cross true
  exact (h₁ v hv).not_ge (h₂ u hu).le

/-- If `D` has no loops and `a, b, f` give an interval filament representation of `net D`,
there exist a side assignment and a real rank that strictly increases along each arc of
`D` whose endpoints have the same side. -/
public theorem split_of_net (hD : ∀ x, ¬D x x)
    (H : IsIntervalFilamentRepresentation (net D) a b f) : Split D := by
  obtain ⟨i, hi⟩ := free_core H
  let m := mark (X := X) i
  have sep (y z : Option X) (h : y ≠ z) : b (m y) < a (m z) ∨ b (m z) < a (m y) :=
    separate H (by simp [m, h.symm]) (fun e => e.2)
      (hi z _ rfl (by simp [net, m, Link, h.symm]))
      (hi y _ rfl (by simp [net, m, Link, h]))
  let left (x : X) := a (m (some x)) < a (m none)
  refine ⟨fun x => decide (left x),
    fun x => if left x then -a (m (some x)) else a (m (some x)), fun x y hxy hs => ?_⟩
  have hne : x ≠ y := fun e => hD y (e ▸ hxy)
  let p := path i x
  have join (z : Option X) (hz : z = none ∨ z = some x) :
      ∃ t, (a p ≤ t ∧ t ≤ b p) ∧ a (m z) ≤ t ∧ t ≤ b (m z) := by
    obtain ⟨t, h, -⟩ := (H.2 p (m z) (by simp [p, m])).mp
      ⟨by simp [p, m], rfl, hz⟩
    exact ⟨t, h⟩
  obtain ⟨u, hu⟩ := join none (Or.inl rfl)
  obtain ⟨v, hv⟩ := join (some x) (Or.inr rfl)
  have ho := sep none (some y) (by simp)
  have hx := sep (some x) (some y) (by simp [hne])
  -- The path cannot hide under the forbidden marker: it meets the origin.
  have hp : b p < a (m (some y)) ∨ b (m (some y)) < a p := by
    refine separate H (by simp [p, m]) (by simp [net, Link, p, m, hne.symm])
      (hi _ _ rfl (by simp [net, p, Link, hxy])) ?_
    rintro ⟨ha, hb, -⟩
    grind only
  have hy := (H.1 (m (some y))).1
  dsimp only at hs ⊢
  by_cases hl : left x
  · have hl' : left y := of_decide_eq_true (hs.symm.trans (decide_eq_true hl))
    rw [ite_eq_left hl, ite_eq_left hl', neg_lt_neg_iff]
    unfold left at hl hl'
    grind only
  · have hl' : ¬left y := fun hh => hl (of_decide_eq_true (hs.trans (decide_eq_true hh)))
    rw [ite_eq_right hl, ite_eq_right hl']
    unfold left at hl hl'
    grind only

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
