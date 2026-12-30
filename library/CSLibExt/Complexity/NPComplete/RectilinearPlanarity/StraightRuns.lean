/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CoordinateOrder
import Mathlib.Tactic.FinCases

/-!
# Counting northeast quadrants along straight runs

At a grid site count the northeast sector of a starting vertex, or
the northeast side of an interior point of a segment. A second count
records signed crossings of the eastward ray from the cell center.
Both counts add when a side is split at a straight vertex.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager
open scoped Fin.CommRing

/-- The open part of a directed segment between lattice points. -/
def Between (x y z : ℤ × ℤ) (i : Fin 4) : Prop := Goes x z i ∧ Goes z y i

/-- On an interior point the northeast quadrant is to the left of
east or south. At the starting point use the turn to determine if
the face includes this quadrant. -/
def Claims (z x y : ℤ × ℤ) (i : Fin 4) (t : ℤ) : Prop :=
  (z = x ∧ (i = 0 ∨ i = 3 ∧ t ≠ 1 ∨ i = 2 ∧ t < 0)) ∨
    ((i = 0 ∨ i = 3) ∧ Between x y z i)

/-- The change in the indicator of being above the cell center,
counted only for segments starting to its right. -/
def crossing (z x y : ℤ × ℤ) : ℤ :=
  if z.1 < x.1 then (if z.2 < y.2 then 1 else 0) - (if z.2 < x.2 then 1 else 0) else 0

open Classical in
/-- The northeast quadrant count minus the signed ray crossing count. -/
def excess (z x y : ℤ × ℤ) (i : Fin 4) (t : ℤ) : ℤ :=
  (if Claims z x y i t then 1 else 0) - crossing z x y

/-- Excess for one step at a given placement. -/
def weight (p : Placement) (z : ℤ × ℤ) (a : Step) : ℤ :=
  excess z (p a.edge.src) (p a.edge.dst) a.edge.dir a.turn

variable {x y w z : ℤ × ℤ} {i : Fin 4} {p : Placement}

/-- Two segments in the same direction concatenate in that direction. -/
theorem Goes.trans (hx : Goes x y i) (hy : Goes y w i) : Goes x w i := by
  fin_cases i <;> simp [Goes] at * <;> omega

/-- Signed crossings cancel on a pair of opposite traversals. -/
theorem crossing_rev (z : ℤ × ℤ) (h : Goes x y i) : crossing z x y = -crossing z y x := by
  fin_cases i <;> simp [Goes, crossing] at * <;> grind

private theorem join_cr (hx : Goes x y i) (hy : Goes y w i) :
    crossing z x y + crossing z y w = crossing z x w := by
  fin_cases i <;> simp [Goes, crossing] at * <;> grind

/-- Excess adds when inserting a straight vertex. -/
theorem excess_join (t : ℤ) (hx : Goes x y i) (hy : Goes y w i) :
    excess z x y i t + excess z y w i 0 = excess z x w i t := by
  classical
  unfold excess
  rw [sub_add_sub_comm, join_cr hx hy]
  congr 1
  fin_cases i <;> simp [Claims, Between, Goes, Prod.ext_iff] at * <;> grind

variable {l : List Step} {a : Step} {r : ℕ × Fin 4}

/-- An empty list of steps or one starting with a nonzero turn. -/
def StartsTurn (l : List Step) : Prop :=
  ∀ b s, l = b :: s → b.turn ≠ 0

private theorem compress (h : Trace (a :: l) a.start r)
    (hf : ∀ b ∈ a :: l, Fits p b.edge) (z : ℤ × ℤ) :
    ∃ u s, Trace s (u, a.edge.dir) r ∧ StartsTurn s ∧ s ⊆ l ∧
      Goes (p a.edge.src) (p u) a.edge.dir ∧ rotation (a :: l) = a.turn + rotation s ∧
      ((a :: l).map (weight p z)).sum =
        excess z (p a.edge.src) (p u) a.edge.dir a.turn + (s.map (weight p z)).sum := by
  induction l generalizing a with
  | nil =>
    exact ⟨a.edge.dst, [], (show _ ∧ _ ∧ _ from h).2.2, by simp [StartsTurn],
      by simp, hf _ (by simp), by simp [rotation], rfl⟩
  | cons b l ih =>
    rw [Trace] at h
    have ht := h.2.2
    by_cases hb : b.turn = 0
    · rw [Trace] at ht
      have hd : a.edge.dir = b.edge.dir := by
        have he : ∀ i j : Fin 4, j ≠ i + 2 → ons_turnPow i j = 0 → i = j := by decide
        exact (congrArg Prod.snd ht.1).trans (he _ _ ht.2.1 hb)
      have hv : a.edge.dst = b.edge.src := congrArg Prod.fst ht.1
      obtain ⟨u, s, hs, hn, hsub, hg, hr, hw⟩ := ih (a := b) (by rw [← ht.1]; exact h.2.2)
        (fun j hj => hf _ (List.mem_cons_of_mem _ hj))
      have ha : Goes (p a.edge.src) (p b.edge.src) b.edge.dir := by
        rw [← hv, ← hd]
        exact hf a (by simp)
      refine ⟨u, s, hd.symm ▸ hs, hn, fun _ hx => List.mem_cons_of_mem _ (hsub hx),
        hd.symm ▸ ha.trans hg, ?_, ?_⟩
      · rw [show rotation (a :: b :: l) = a.turn + rotation (b :: l) by simp [rotation],
          hr, hb, zero_add]
      rw [List.map_cons, List.sum_cons, hw, hb, ← add_assoc]
      unfold weight
      rw [hv, hd, excess_join _ ha hg]
    · exact ⟨a.edge.dst, b :: l, ht, by simpa [StartsTurn] using hb, by rfl,
        hf _ (by simp), by simp [rotation], rfl⟩

/-- A trace respecting the placement, with turns zero or `t` and a nonzero first turn if
nonempty. Here `i` is the initial arrival heading plus `t`, `x` and `y` are the endpoint
coordinates, `k` is the total turn and `s` is the total excess at `z`. -/
def Runs (p : Placement) (z : ℤ × ℤ) (t : ℤ) (i : Fin 4) (x y : ℤ × ℤ) (k s : ℤ) :
    Prop :=
  ∃ (l : List Step) (u v : ℕ × Fin 4), Trace l u v ∧ StartsTurn l ∧
    (∀ b ∈ l, Fits p b.edge ∧ (b.turn = 0 ∨ b.turn = t)) ∧
    u.2 + (t : Fin 4) = i ∧ p u.1 = x ∧ p v.1 = y ∧
    rotation l = k ∧ (l.map (weight p z)).sum = s

variable {t k s : ℤ}

/-- For a trace satisfying `Runs`, either the endpoint coordinates agree and both totals
vanish or the first side of heading `i` splits off with its excess and turn `t`, leaving
runs starting in direction `i + t`. -/
theorem Runs.uncons (h : Runs p z t i x y k s) :
    (k = 0 ∧ x = y ∧ s = 0) ∨
    ∃ u b, Goes x u i ∧ s = excess z x u i t + b ∧
      Runs p z t (i + (t : Fin 4)) u y (k - t) b := by
  obtain ⟨l, u, v, ht, hn, hf, rfl, rfl, rfl, rfl, rfl⟩ := h
  cases l with
  | nil =>
    rw [Trace] at ht
    subst v
    exact .inl ⟨rfl, rfl, rfl⟩
  | cons a l =>
    rw [Trace] at ht
    obtain ⟨rfl, hne, ht⟩ := ht
    have ha := (hf a (by simp)).2.resolve_left (hn _ _ rfl)
    have hd : a.start.2 + (t : Fin 4) = a.edge.dir := by
      rw [← ha]
      exact (by decide : ∀ i j : Fin 4, j ≠ i + 2 → i + (ons_turnPow i j : Fin 4) = j) _ _ hne
    obtain ⟨w, r, hr, hn, hs, hg, hk, hw⟩ := compress (a := a) (l := l)
      (by rw [Trace]; exact ⟨rfl, hne, ht⟩) (fun b hb => (hf b hb).1) z
    rw [hd]
    subst t
    exact .inr ⟨_, _, hg, hw, r, _, _, hr, hn,
      fun _ h => hf _ (List.mem_cons_of_mem _ (hs h)), rfl, rfl, rfl, by omega, rfl⟩

private theorem Runs.sign (h : Runs p z t i x y k s) :
    (t = 1 → 0 ≤ k) ∧ (t = -1 → k ≤ 0) := by
  obtain ⟨l, _, _, _, _, hh, _, _, _, rfl, _⟩ := h
  clear * - hh
  induction l with
  | nil => simp [rotation]
  | cons a l ih =>
    have hs := ih fun _ h => hh _ (List.mem_cons_of_mem _ h)
    have ha := (hh a (by simp)).2
    rw [show rotation (a :: l) = a.turn + rotation l by simp [rotation]]
    omega

/-- For `Runs` with nonzero total turn, a first side of heading `i` splits off with its
excess and turn `t`, leaving runs starting in direction `i + t`. -/
theorem Runs.peel (h : Runs p z t i x y k s) (hk : k ≠ 0) :
    ∃ u b, Goes x u i ∧ s = excess z x u i t + b ∧
      Runs p z t (i + (t : Fin 4)) u y (k - t) b :=
  h.uncons.resolve_left fun h => hk h.1

/-- For `Runs` with equal endpoint coordinates, `t = ±1` and total turn `4 * t`, there
are four consecutive sides returning to the start with headings increasing by `t` from
`i`, whose excesses sum to `s`. -/
theorem Runs.four (h : Runs p z t i x x (4 * t) s) (ht : t = 1 ∨ t = -1) :
    ∃ a b c, Goes x a i ∧ Goes a b (i + (t : Fin 4)) ∧
      Goes b c (i + t + t : Fin 4) ∧ Goes c x (i + t + t + t : Fin 4) ∧
      s = excess z x a i t + (excess z a b (i + t) t +
        (excess z b c (i + t + t) t + excess z c x (i + t + t + t) t)) := by
  obtain ⟨a, _, ha, rfl, h₁⟩ := h.peel (by omega)
  obtain ⟨b, _, hb, rfl, h₂⟩ := h₁.peel (by omega)
  obtain ⟨c, _, hc, rfl, h₃⟩ := h₂.peel (by omega)
  obtain ⟨d, _, hd, rfl, h₄⟩ := h₃.peel (by omega)
  rcases h₄.uncons with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, hh⟩
  · exact ⟨a, b, c, ha, hb, hc, hd, by simp⟩
  · have := hh.sign
    omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
