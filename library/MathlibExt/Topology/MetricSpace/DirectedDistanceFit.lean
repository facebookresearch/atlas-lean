/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fitting a pseudometric to directed pair costs

Symmetry couples the measurements in the two directions. The triangle inequality adds a
constraint from every finite chain, not only from a direct trip and its reverse.
-/

public section

open Set

namespace Metric

variable {X : Type*}

/-- **Cost of a finite chain with specified intermediate vertices.**
Given real pair costs $w(x,y)$, this sums the costs of the successive edges from $x$ through
an ordered list of intermediate vertices to $y$. The empty list gives the single direct edge
of cost $w(x,y)$, including when $x=y$.

Source: defined here for the metric approximation problem derived from Jiří Lebl,
*Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262, https://www.jirka.org/ra/. -/
private def chainCost (w : X → X → ℝ) (x : X) (l : List X) (y : X) : ℝ :=
  l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x

private lemma cost_cons (w : X → X → ℝ) (x a : X) (l : List X) (y : X) :
    chainCost w x (a :: l) y = w x a + chainCost w a l y := rfl

private lemma cost_nil (w : X → X → ℝ) (x y : X) : chainCost w x [] y = w x y := rfl

private lemma cost_join (w : X → X → ℝ) (x y z : X) (l m : List X) :
    chainCost w x (l ++ y :: m) z = chainCost w x l y + chainCost w y m z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, cost_cons, ih, add_assoc]

private lemma cost_rev {w : X → X → ℝ} (hs : ∀ a b, w a b = w b a) (x y : X) (l : List X) :
    chainCost w y l.reverse x = chainCost w x l y := by
  induction l generalizing x with
  | nil => exact hs y x
  | cons a l ih =>
    rw [List.reverse_cons, cost_join, ih, cost_cons, cost_nil, hs a x, add_comm]

private lemma cost_add (w : X → X → ℝ) (e : ℝ) (x y : X) (l : List X) :
    chainCost (fun i j ↦ w i j + e) x l y = chainCost w x l y + (l.length + 1 : ℝ) * e := by
  induction l generalizing x with
  | nil => simp [cost_nil]
  | cons a l ih => simp only [cost_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma dist_le_cost (d : PseudoMetricSpace X) {w : X → X → ℝ} (h : ∀ x y, d.dist x y ≤ w x y)
    (x y : X) (l : List X) : d.dist x y ≤ chainCost w x l y := by
  induction l generalizing x with
  | nil => exact h x y
  | cons a l ih => exact (d.dist_triangle x a y).trans (add_le_add (h x a) (ih a))

private noncomputable def gap (w : X → X → ℝ) (x y : X) := sInf (range (fun l ↦ chainCost w x l y))

private lemma cost_nonneg {w : X → X → ℝ} (hw : ∀ x y, 0 ≤ w x y) (x y : X) (l : List X) :
    0 ≤ chainCost w x l y := by
  induction l generalizing x with
  | nil => exact hw x y
  | cons a l ih => exact add_nonneg (hw x a) (ih a)

private lemma gap_le {w : X → X → ℝ} (hw : ∀ x y, 0 ≤ w x y) (x y : X) (l : List X) :
    gap w x y ≤ chainCost w x l y :=
  csInf_le ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ cost_nonneg hw x y m⟩ (mem_range_self l)

private lemma le_gap {w : X → X → ℝ} {x y : X} {c : ℝ} (h : ∀ l, c ≤ chainCost w x l y) :
    c ≤ gap w x y := le_csInf (range_nonempty _) (fun _ ⟨l, hl⟩ ↦ hl ▸ h l)

private lemma gap_triangle {w : X → X → ℝ} (hw : ∀ x y, 0 ≤ w x y) (x y z : X) :
    gap w x z ≤ gap w x y + gap w y z := by
  have h (l : List X) : gap w x z - chainCost w x l y ≤ gap w y z := by
    apply le_gap; intro m
    have hh := gap_le hw x z (l ++ y :: m)
    rw [cost_join] at hh
    linarith
  have h' : gap w x z - gap w y z ≤ gap w x y := le_gap (fun l ↦ by linarith [h l])
  linarith

/-- **Finite-chain criterion for fitting a directed table by a pseudometric.**
Let $t$ be a nonnegative real cost table with zero diagonal on a set $X$, and fix $e\ge0$.
Write $w(x,y)=\min(t(x,y),t(y,x))$. A pseudometric differs from $t$ by at most $e$ on every
ordered pair if and only if, along every chain from $x$ to $y$ with $m$ edges ($m\ge1$),
$t(x,y)$ is at most the sum of the $w$-costs along the chain plus $(m+1)e$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262,
https://www.jirka.org/ra/, asks whether the stated directed walking times themselves form a
metric, not how to approximate a general table. -/
theorem exists_pseudometric_fit_iff_chain (t : X → X → ℝ) (ht : ∀ x y, 0 ≤ t x y)
    (h0 : ∀ x, t x x = 0) {e : ℝ} (he : 0 ≤ e) :
    let chainCost := fun (w : X → X → ℝ) (x : X) (l : List X) (y : X) ↦
      l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x
    (∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ e) ↔
      ∀ x y l, t x y ≤ chainCost (fun a b ↦ min (t a b) (t b a)) x l y +
        (l.length + 2 : ℝ) * e := by
  classical
  let w (a b : X) := min (t a b) (t b a)
  let u (a b : X) := w a b + e
  have hu (a b : X) : 0 ≤ u a b := add_nonneg (le_min (ht ..) (ht ..)) he
  constructor
  · rintro ⟨d, hd⟩ x y l
    have hb (a b : X) : d.dist a b ≤ u a b := by
      have ha := (abs_sub_le_iff.mp (hd a b)).1
      have hb := (abs_sub_le_iff.mp (hd b a)).1
      rw [d.dist_comm b a] at hb
      change d.dist a b ≤ min (t a b) (t b a) + e
      rw [← min_add_add_right]
      exact le_min (by linarith) (by linarith)
    have hlen := dist_le_cost d hb x y l
    have hl := (abs_sub_le_iff.mp (hd x y)).2
    dsimp only [u] at hlen
    rw [cost_add] at hlen
    change t x y ≤ chainCost w x l y + _
    linarith
  · intro h
    have hle (x y : X) : t x y - e ≤ gap u x y := by
      apply le_gap; intro l
      dsimp only [u]; rw [cost_add]
      have H := h x y l
      change t x y ≤ chainCost w x l y + _ at H
      linarith
    have hsym (x y : X) : gap u x y = gap u y x := by
      have aux (a b : X) : gap u a b ≤ gap u b a := by
        apply le_gap; intro l
        simpa only [cost_rev (w := u) (fun s t' ↦ by simp [u, w, min_comm])] using
          gap_le hu a b l.reverse
      exact (aux x y).antisymm (aux y x)
    let f (x y : X) := if x = y then 0 else gap u x y
    have hf (x y : X) : 0 ≤ f x y := by
      by_cases hn : x = y <;> simp [f, hn, le_gap (cost_nonneg hu x y)]
    let d : PseudoMetricSpace X := {
      dist := f
      dist_self := fun x ↦ by simp [f]
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [f, h, Ne.symm, hsym x y]
      dist_triangle := fun x y z ↦ by
        rcases eq_or_ne x z with rfl | hxz
        · simpa [f] using add_nonneg (hf x y) (hf y x)
        rcases eq_or_ne x y with rfl | hxy
        · simp [f]
        rcases eq_or_ne y z with rfl | hyz
        · simp [f]
        simpa only [f, ite_eq_right hxy, ite_eq_right hyz, ite_eq_right hxz] using
          gap_triangle hu x y z }
    refine ⟨d, fun x y ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simpa [d, f, h0] using he
    · have hupper : gap u x y ≤ t x y + e := (gap_le hu x y []).trans
        (add_le_add_left (min_le_left (t x y) (t y x)) e)
      change |f x y - t x y| ≤ e
      simp only [f, ite_eq_right hxy, abs_sub_le_iff]
      constructor <;> linarith [hle x y]

/-- **Least uniform pseudometric error as a supremum of normalized chain defects.**
Let $t$ be a bounded nonnegative table on a nonempty set, with zero diagonal. For each chain
from $x$ to $y$ with $m\ge1$ edges, subtract from $t(x,y)$ the sum over its edges of the
smaller of the two directional costs, then divide by $m+1$. The supremum of these numbers
together with zero is the least attainable uniform error of a pseudometric fit.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262,
https://www.jirka.org/ra/, poses the question of exact metric compatibility for one example.
It does not ask for the optimum over approximations. -/
theorem isLeast_uniform_error_chain_defects [Nonempty X] (t : X → X → ℝ) (ht : ∀ x y, 0 ≤ t x y)
    (h0 : ∀ x, t x x = 0) (hb : ∃ B, ∀ x y, t x y ≤ B) :
    let chainCost := fun (w : X → X → ℝ) (x : X) (l : List X) (y : X) ↦
      l.foldr (fun a f b ↦ w b a + f a) (fun b ↦ w b y) x
    IsLeast {e : ℝ | ∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ e}
      (sSup (insert 0 {r : ℝ | ∃ x y l, r = (t x y - chainCost
        (fun a b ↦ min (t a b) (t b a)) x l y) / (l.length + 2 : ℝ)})) := by
  let w (a b : X) := min (t a b) (t b a)
  let v (x y : X) (l : List X) := (t x y - chainCost w x l y) / (l.length + 2 : ℝ)
  let S := insert (0 : ℝ) {r | ∃ x y l, r = v x y l}
  change IsLeast _ (sSup S)
  have hp (l : List X) : 0 < (l.length + 2 : ℝ) := by positivity
  have hv (x y : X) (l : List X) (R : ℝ) : v x y l ≤ R ↔
      t x y ≤ chainCost w x l y + (l.length + 2 : ℝ) * R := by
    rw [show v x y l = _ from rfl, div_le_iff₀ (hp l)]
    constructor <;> intro h <;> linarith
  obtain ⟨B, hB⟩ := hb
  have hS : BddAbove S := by
    refine ⟨max 0 B, ?_⟩
    rintro r (rfl | ⟨x, y, l, rfl⟩)
    · exact le_max_left ..
    · apply (hv ..).mpr
      have hmul : max 0 B ≤ (l.length + 2 : ℝ) * max 0 B :=
        le_mul_of_one_le_left (le_max_left ..) (by linarith [Nat.cast_nonneg (α := ℝ) l.length])
      linarith [hB x y, le_max_right 0 B, cost_nonneg (fun a b ↦ le_min (ht a b) (ht b a)) x y l]
  have hz : 0 ∈ S := mem_insert ..
  refine ⟨(exists_pseudometric_fit_iff_chain t ht h0 (le_csSup hS hz)).mpr ?_, ?_⟩
  · exact fun x y l ↦ (hv ..).mp (le_csSup hS (mem_insert_of_mem _ ⟨x, y, l, rfl⟩))
  · rintro R ⟨d, hd⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hR := (abs_nonneg _).trans (hd x₀ x₀)
    have hc := (exists_pseudometric_fit_iff_chain t ht h0 hR).mp ⟨d, hd⟩
    apply csSup_le ⟨0, hz⟩
    rintro r (rfl | ⟨x, y, l, rfl⟩)
    · exact hR
    · exact (hv ..).mpr (hc x y l)

/-- **Optimal uniform fit for directed costs satisfying the triangle inequality.**
Let $t(x,y)$ be a real table with zero diagonal satisfying the directed triangle inequality.
Suppose every directional difference $|t(x,y)-t(y,x)|$ is bounded by $2e$ and some pair
attains $2e$. The least uniform error of a pseudometric approximation is then $e$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.1, Exercise 7.1.4, p. 262,
https://www.jirka.org/ra/, poses the metric question for one walking-time table but does not
ask for a least-error approximation. -/
theorem isLeast_error_of_directed_triangle (t : X → X → ℝ) (h0 : ∀ x, t x x = 0)
    (htri : ∀ x y z, t x z ≤ t x y + t y z) {e : ℝ}
    (hbound : ∀ x y, |t x y - t y x| ≤ 2 * e) (hatt : ∃ x y, |t x y - t y x| = 2 * e) :
    IsLeast {r : ℝ | ∃ d : PseudoMetricSpace X, ∀ x y, |d.dist x y - t x y| ≤ r} e := by
  let d : PseudoMetricSpace X := {
    dist := fun x y ↦ (t x y + t y x) / 2
    dist_self := fun x ↦ by simp [h0]
    dist_comm := fun x y ↦ by rw [add_comm]
    dist_triangle := fun x y z ↦ by linarith [htri x y z, htri z y x] }
  refine ⟨⟨d, fun x y ↦ ?_⟩, ?_⟩
  · change |(t x y + t y x) / 2 - t x y| ≤ e
    rw [abs_le]
    have H := abs_le.mp (hbound x y)
    constructor <;> linarith
  · rintro R ⟨g, hg⟩
    obtain ⟨x, y, hxy⟩ := hatt
    have H := abs_sub_le (t x y) (g.dist x y) (t y x)
    rw [abs_sub_comm (t x y) (g.dist x y)] at H
    have hrev := hg y x
    rw [g.dist_comm y x] at hrev
    linarith [hg x y]

end Metric
