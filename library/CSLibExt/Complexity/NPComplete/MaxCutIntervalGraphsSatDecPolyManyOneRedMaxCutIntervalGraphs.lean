/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Complexity.NPComplete.MaxCutIntervalGraphsMemNP
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to MAX CUT on interval graphs

The reduction from SAT uses the independent-set encoding. Two anchors and a three-edge
block for each conflict give a cut threshold. The interval construction replaces each
vertex by a group of long intervals and point intervals, and each edge by a linking
interval. The long groups give a cut bonus when the link's endpoints lie on opposite sides.

The resulting edge list and threshold give a polynomial-time many-one reduction.

Source: R. Adhikary, K. Bose, S. Mukherjee and B. Roy, "Complexity of maximum cut on interval
graphs", Discrete & Computational Geometry 70(2) (2023), 307–322, Theorem 1
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

open Cslib.Complexity.Karp (edgeGraph pairs mem_pairs pairs_nodup)
open MetaMathlibExt.BitstringEncoding

private abbrev Edge := ℕ × ℕ

/-- The closed intervals with endpoints `a` and `b` intersect, assuming both are nonempty. -/
private def overlaps (a b : Edge) : Bool :=
  decide (a.1 ≤ b.2 ∧ b.1 ≤ a.2)

private theorem overlaps_comm (a b : Edge) : overlaps a b = overlaps b a := by
  simp [overlaps, and_comm]

private theorem overlaps_iff_inter_nonempty {a b : Edge} (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) :
    overlaps a b = true ↔
      (Set.Icc (a.1 : ℝ) (a.2 : ℝ) ∩ Set.Icc (b.1 : ℝ) (b.2 : ℝ)).Nonempty := by
  simp only [overlaps, decide_eq_true_eq]
  constructor
  · rintro ⟨hab, hba⟩
    refine ⟨max (a.1 : ℝ) (b.1 : ℝ), ⟨le_max_left _ _, max_le ?_ ?_⟩,
      le_max_right _ _, max_le ?_ ?_⟩ <;> exact_mod_cast (by assumption : _ ≤ _)
  · rintro ⟨x, ⟨hax, hxa⟩, hbx, hxb⟩
    exact ⟨by exact_mod_cast hax.trans hxb, by exact_mod_cast hbx.trans hxa⟩

private def orderedPairs (n : ℕ) : List Edge :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (i, ·)

private theorem orderedPairs_perm (n : ℕ) : (orderedPairs n).Perm (pairs n) := by
  apply (List.perm_ext_iff_of_nodup ?_ (pairs_nodup n)).2
  · rintro ⟨i, j⟩
    simp [orderedPairs]
    omega
  · rw [orderedPairs, List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range.filter _).map (Prod.mk_right_injective i), ?_⟩
    refine List.nodup_range.imp fun {i j} hij p hi hj => hij ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, _, h⟩ := List.mem_map.mp hj
    exact (congrArg Prod.fst h).symm

private def intervalEdges (xs : List Edge) : List Edge :=
  (orderedPairs xs.length).filter fun e => overlaps (xs.getD e.1 (0, 0)) (xs.getD e.2 (0, 0))

private theorem mem_intervalEdges {xs : List Edge} {i j : ℕ} :
    (i, j) ∈ intervalEdges xs ↔
      i < j ∧ j < xs.length ∧ overlaps (xs.getD i (0, 0)) (xs.getD j (0, 0)) = true := by
  simp only [intervalEdges, List.mem_filter, (orderedPairs_perm _).mem_iff, mem_pairs]
  tauto

private theorem intervalEdges_wellFormed (xs : List Edge) (k : ℕ) :
    MaxCut.WellFormed (xs.length, intervalEdges xs, k) := by
  refine ⟨((orderedPairs_perm _).nodup_iff.mpr (pairs_nodup _)).filter _, ?_⟩
  rintro ⟨i, j⟩ he
  obtain ⟨hij, hj, _⟩ := mem_intervalEdges.mp he
  exact ⟨hij.trans hj, hj, hij.ne, fun h => hij.not_gt (mem_intervalEdges.mp h).1⟩

private theorem intervalEdges_isIntervalGraph (xs : List Edge)
    (hxs : ∀ p ∈ xs, p.1 ≤ p.2) : IsIntervalGraph (edgeGraph xs.length (intervalEdges xs)) := by
  let endpoint (v : Fin xs.length) : Edge := xs.getD v (0, 0)
  have horder (v : Fin xs.length) : (endpoint v).1 ≤ (endpoint v).2 := by
    change (xs.getD v (0, 0)).1 ≤ (xs.getD v (0, 0)).2
    rw [List.getD_eq_getElem _ _ v.isLt]
    exact hxs _ (List.getElem_mem v.isLt)
  refine ⟨fun v => (endpoint v).1, fun v => (endpoint v).2,
    fun v => Nat.cast_le.mpr (horder v), ?_⟩
  intro u v hne
  rw [← overlaps_iff_inter_nonempty (horder u) (horder v)]
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_intervalEdges, u.isLt, v.isLt]
  rcases lt_or_gt_of_ne hval with huv | hvu
  · simp [endpoint, hne, huv, huv.not_gt]
  · simp [endpoint, hne, hvu, hvu.not_gt, overlaps_comm]

private def cutScore (es : List Edge) (colour : ℕ → Bool) : ℕ :=
  es.countP fun e => colour e.1 != colour e.2

private theorem maxCutFeasible_iff_cutScore (xs : List Edge) (k : ℕ) :
    MaxCutFeasible (xs.length, intervalEdges xs, k) ↔
      ∃ colour : ℕ → Bool, k ≤ cutScore (intervalEdges xs) colour := by
  classical
  constructor
  · rintro ⟨S, _, cut, hsub, hk, hcut⟩
    let colour (v : ℕ) := decide (v ∈ S)
    let cross (e : Edge) := colour e.1 != colour e.2
    have hall : cut.filter cross = cut := List.filter_eq_self.mpr fun e he => by
      rcases hcut e he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [cross, colour, ha, hb]
    have h := (hsub.filter cross).length_le
    rw [hall, ← List.countP_eq_length_filter] at h
    exact ⟨colour, hk.trans h⟩
  · rintro ⟨colour, hk⟩
    let S := (Finset.range xs.length).filter fun v => colour v
    let cross (e : Edge) := colour e.1 != colour e.2
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      (intervalEdges xs).filter cross, List.filter_sublist, ?_, ?_⟩
    · rwa [← List.countP_eq_length_filter]
    · intro e he
      obtain ⟨hh, hc⟩ := List.mem_filter.mp he
      obtain ⟨h₁, h₂, _, _⟩ := (intervalEdges_wellFormed xs k).2 e hh
      have hmem (v : ℕ) (hv : v < xs.length) : v ∈ S ↔ colour v = true := by simp [S, hv]
      rw [hmem _ h₁, hmem _ h₂]
      cases hl : colour e.1 <;> cases hr : colour e.2 <;> simp_all [cross]

private def bipartiteScore (s t x y : ℤ) : ℤ :=
  x * (t - y) + (s - x) * y

private theorem bipartiteScore_nonneg {s t x y : ℤ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ s) (hy₀ : 0 ≤ y) (hy₁ : y ≤ t) :
    0 ≤ bipartiteScore s t x y := by
  unfold bipartiteScore
  positivity

private theorem bipartiteScore_le {s t x y : ℤ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ s) (hy₀ : 0 ≤ y) (hy₁ : y ≤ t) :
    bipartiteScore s t x y ≤ s * t := by
  have h₁ := mul_nonneg hx₀ hy₀
  have h₂ := mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hy₁)
  unfold bipartiteScore
  linarith only [h₁, h₂]

private theorem score_change {s t x x' y : ℤ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ t) :
    bipartiteScore s t x y - bipartiteScore s t x' y ≤ |x - x'| * t := by
  have ht : 0 ≤ t := hy₀.trans hy₁
  calc
    _ = (x - x') * (t - 2 * y) := by unfold bipartiteScore; ring
    _ ≤ |(x - x') * (t - 2 * y)| := le_abs_self _
    _ = |x - x'| * |t - 2 * y| := abs_mul _ _
    _ ≤ |x - x'| * t :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

private def cliqueScore (n x : ℤ) : ℤ := x * (n - x)

private theorem cliqueScore_change {p x y x' y' : ℤ}
    (hx : 0 ≤ x ∧ x ≤ p) (hy : 0 ≤ y ∧ y ≤ p)
    (hx' : 0 ≤ x' ∧ x' ≤ p) (hy' : 0 ≤ y' ∧ y' ≤ p) :
    cliqueScore (2 * p) (x + y) - cliqueScore (2 * p) (x' + y') ≤
      (|x - x'| + |y - y'|) * (2 * p) := by
  have hp : 0 ≤ 2 * p := by omega
  calc
    _ = ((x - x') + (y - y')) * (2 * p - (x + y + x' + y')) := by
      unfold cliqueScore
      ring
    _ ≤ |((x - x') + (y - y')) * (2 * p - (x + y + x' + y'))| := le_abs_self _
    _ = |(x - x') + (y - y')| * |2 * p - (x + y + x' + y')| := abs_mul _ _
    _ ≤ |(x - x') + (y - y')| * (2 * p) :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega, by omega⟩) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_add_le _ _) hp

private def halfScore (p q t m z w x a : ℤ) : ℤ :=
  bipartiteScore p q x a + bipartiteScore p t x z + bipartiteScore q m a w

/-- Point intervals in a group have the same neighbours, so a uniform colouring is optimal. -/
private theorem halfScore_uniform_short {p q t m z w x a : ℤ} (ha : 0 ≤ a ∧ a ≤ q) :
    ∃ b : ℤ, (b = 0 ∨ b = q) ∧ halfScore p q t m z w x a ≤ halfScore p q t m z w x b := by
  have key (b : ℤ) : halfScore p q t m z w x b - halfScore p q t m z w x a =
      (b - a) * (p - 2 * x + (m - 2 * w)) := by
    unfold halfScore bipartiteScore
    ring
  by_cases hs : 0 ≤ p - 2 * x + (m - 2 * w)
  · refine ⟨q, Or.inr rfl, sub_nonneg.mp ?_⟩
    rw [key]
    exact mul_nonneg (sub_nonneg.mpr ha.2) hs
  · refine ⟨0, Or.inl rfl, sub_nonneg.mp ?_⟩
    rw [key]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (le_of_not_ge hs)

private theorem opposite_long_score {p q x a : ℤ} (hx : 0 ≤ x ∧ x ≤ p)
    (ha : a = 0 ∨ a = q) :
    ∃ y : ℤ, (y = 0 ∧ a = q ∨ y = p ∧ a = 0) ∧
      bipartiteScore p q y a - bipartiteScore p q x a = |x - y| * q := by
  rcases ha with rfl | rfl
  · refine ⟨p, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [abs_of_nonpos (by omega : x - p ≤ 0)]
    unfold bipartiteScore
    ring
  · refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [abs_of_nonneg (by omega : 0 ≤ x - 0)]
    unfold bipartiteScore
    ring

private def vertexScore (p q t u m z w r x y a b : ℤ) : ℤ :=
  cliqueScore (2 * p) (x + y) +
    halfScore p q t m z r x a + halfScore p q u m w r y b

/-- With the link colours fixed, two complementary monochromatic long groups suffice. -/
private theorem vertexScore_normalize {p q t u m z w r x y a b : ℤ}
    (hx : 0 ≤ x ∧ x ≤ p) (hy : 0 ≤ y ∧ y ≤ p) (ha : 0 ≤ a ∧ a ≤ q) (hb : 0 ≤ b ∧ b ≤ q)
    (hz : 0 ≤ z ∧ z ≤ t) (hw : 0 ≤ w ∧ w ≤ u) (hr : 0 ≤ r ∧ r ≤ m)
    (ht : 2 * p + t ≤ q) (hu : 2 * p + u ≤ q)
    (hlarge : p * u + q * m ≤ p * p) :
    let V := vertexScore p q t u m z w r
    V x y a b ≤ max (V p 0 0 q) (V 0 p q 0) := by
  dsimp only
  have hp : 0 ≤ p := hx.1.trans hx.2
  have hq : 0 ≤ q := ha.1.trans ha.2
  obtain ⟨a', ha', hsa⟩ := halfScore_uniform_short (p := p) (t := t) (m := m) (z := z)
    (w := r) (x := x) ha
  obtain ⟨b', hb', hsb⟩ := halfScore_uniform_short (p := p) (t := u) (m := m) (z := w)
    (w := r) (x := y) hb
  obtain ⟨x', hxa, hxa'⟩ := opposite_long_score hx ha'
  obtain ⟨y', hyb, hyb'⟩ := opposite_long_score hy hb'
  have hx' : 0 ≤ x' ∧ x' ≤ p := by rcases hxa with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hy' : 0 ≤ y' ∧ y' ≤ p := by rcases hyb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hclique := cliqueScore_change hx hy hx' hy'
  have hleft := score_change (s := p) (x := x) (x' := x') hz.1 hz.2
  have hright := score_change (s := p) (x := y) (x' := y') hw.1 hw.2
  have htx := mul_le_mul_of_nonneg_left ht (abs_nonneg (x - x'))
  have huy := mul_le_mul_of_nonneg_left hu (abs_nonneg (y - y'))
  have hround : vertexScore p q t u m z w r x y a' b' ≤
      vertexScore p q t u m z w r x' y' a' b' := by
    unfold vertexScore halfScore
    linarith only [hclique, hleft, hright, hxa', hyb', htx, huy]
  calc
    _ ≤ vertexScore p q t u m z w r x y a' b' := by unfold vertexScore; omega
    _ ≤ vertexScore p q t u m z w r x' y' a' b' := hround
    _ ≤ _ := by
      rcases hxa with ⟨hx0, ha0⟩ | ⟨hx0, ha0⟩ <;>
        rcases hyb with ⟨hy0, hb0⟩ | ⟨hy0, hb0⟩ <;>
        rw [hx0, ha0, hy0, hb0]
      · apply le_trans _ (le_max_right _ _)
        have h₁ := bipartiteScore_le (x := 0) (by rfl) hp hw.1 hw.2
        have h₂ := bipartiteScore_le (x := q) hq le_rfl hr.1 hr.2
        have h₃ := bipartiteScore_nonneg (x := p) hp le_rfl hw.1 hw.2
        have h₄ := bipartiteScore_nonneg (x := 0) (by rfl) hq hr.1 hr.2
        unfold vertexScore halfScore cliqueScore
        have h₅ : bipartiteScore p q 0 q = bipartiteScore p q p 0 := by
          unfold bipartiteScore
          ring
        linarith only [h₁, h₂, h₃, h₄, h₅, hlarge]
      · exact le_max_right _ _
      · exact le_max_left _ _
      · apply le_trans _ (le_max_left _ _)
        have h₁ := bipartiteScore_le (x := p) hp le_rfl hw.1 hw.2
        have h₂ := bipartiteScore_le (x := 0) (by rfl) hq hr.1 hr.2
        have h₃ := bipartiteScore_nonneg (x := 0) (by rfl) hp hw.1 hw.2
        have h₄ := bipartiteScore_nonneg (x := q) hq le_rfl hr.1 hr.2
        unfold vertexScore halfScore cliqueScore
        have h₅ : bipartiteScore p q 0 q = bipartiteScore p q p 0 := by
          unfold bipartiteScore
          ring
        linarith only [h₁, h₂, h₃, h₄, h₅, hlarge]

private def countBetween {α : Type} (cut : α → α → Bool) (xs ys : List α) : ℤ :=
  (xs.map fun x => (ys.countP (cut x) : ℤ)).sum

private def countWithin {α : Type} (cut : α → α → Bool) : List α → ℤ
  | [] => 0
  | x :: xs => (xs.countP (cut x) : ℤ) + countWithin cut xs

private theorem countBetween_add_left {α : Type} (cut : α → α → Bool) (xs ys zs : List α) :
    countBetween cut (xs ++ ys) zs = countBetween cut xs zs + countBetween cut ys zs := by
  simp [countBetween]

private theorem countBetween_add_right {α : Type} (cut : α → α → Bool) (xs ys zs : List α) :
    countBetween cut xs (ys ++ zs) = countBetween cut xs ys + countBetween cut xs zs := by
  induction xs with
  | nil => simp [countBetween]
  | cons x xs ih =>
    change (↑((ys ++ zs).countP (cut x)) : ℤ) + countBetween cut xs (ys ++ zs) =
      (↑(ys.countP (cut x)) + countBetween cut xs ys) +
        (↑(zs.countP (cut x)) + countBetween cut xs zs)
    rw [List.countP_append, Nat.cast_add, ih]
    abel

private theorem countWithin_append {α : Type} (cut : α → α → Bool) (xs ys : List α) :
    countWithin cut (xs ++ ys) =
      countWithin cut xs + countWithin cut ys + countBetween cut xs ys := by
  induction xs with
  | nil => simp [countWithin, countBetween]
  | cons x xs ih =>
    simp only [List.cons_append, countWithin, List.countP_append, Nat.cast_add, countBetween,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem countP_eq_of_mem {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = q x) : xs.countP p = xs.countP q :=
  List.countP_congr fun x hx => by rw [h x hx]

private theorem countBetween_congr {α : Type} {cut cut' : α → α → Bool} {xs ys : List α}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, cut x y = cut' x y) :
    countBetween cut xs ys = countBetween cut' xs ys := by
  unfold countBetween
  congr 1
  exact List.map_congr_left fun x hx => by rw [countP_eq_of_mem (h x hx)]

private theorem countWithin_congr {α : Type} {cut cut' : α → α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, cut x y = cut' x y) :
    countWithin cut xs = countWithin cut' xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [countWithin, countWithin, countP_eq_of_mem (p := cut x) (q := cut' x)
      (fun y hy => h x (by simp) y (by simp [hy])),
      ih fun u hu v hv => h u (by simp [hu]) v (by simp [hv])]

private theorem countWithin_zero {α : Type} {cut : α → α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → cut x y = false)
    (hdiag : ∀ x, cut x x = false) : countWithin cut xs = 0 := by
  have h' : countWithin cut xs = countWithin (fun _ _ => false) xs := by
    apply countWithin_congr
    intro x hx y hy
    by_cases he : x = y
    · simpa [he] using hdiag y
    · exact h x hx y hy he
  rw [h']
  clear h h'
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countWithin, ih]

private theorem pairs_succ_perm (n : ℕ) :
    (pairs (n + 1)).Perm
      (((List.range n).map fun j => (0, j + 1)) ++
        (pairs n).map fun e => (e.1 + 1, e.2 + 1)) := by
  apply (List.perm_ext_iff_of_nodup (pairs_nodup _) ?_).2
  · rintro ⟨i, j⟩
    cases i <;> cases j <;> simp [and_assoc]
  · rw [List.nodup_append]
    refine ⟨List.nodup_range.map ?_, (pairs_nodup _).map ?_, ?_⟩
    · intro a b h
      exact Nat.add_right_cancel (congrArg Prod.snd h)
    · intro a b h
      exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
        (Nat.add_right_cancel (congrArg Prod.snd h))
    · intro a ha b hb hab
      subst b
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e, _, he⟩ := List.mem_map.mp hb
      have := congrArg Prod.fst he
      omega

private theorem countWithin_pairs {α : Type} (cut : α → α → Bool) (xs : List α) (default : α) :
    ((pairs xs.length).countP
      (fun e => cut (xs.getD e.1 default) (xs.getD e.2 default)) : ℤ) = countWithin cut xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, (pairs_succ_perm _).countP_eq]
    simp only [List.countP_append, List.countP_map, Function.comp_def, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_add, countWithin, ih]
    congr 1
    congr 1
    have h : (List.range xs.length).map (fun j => xs.getD j default) = xs := by
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hk']
    conv_rhs => rw [← h, List.countP_map]
    rfl

private abbrev Painted := Edge × Bool

private def crossing (a b : Painted) : Bool := overlaps a.1 b.1 && (a.2 != b.2)

private def withColour (c : ℕ → Bool) (xs : List Edge) : List Painted :=
  xs.zipIdx.map fun p => (p.1, c p.2)

private def blank : Painted := ((0, 0), false)

private theorem cutScore_eq_countWithin (xs : List Painted) :
    (cutScore (intervalEdges (xs.map Prod.fst)) (fun i => (xs.getD i blank).2) : ℤ) =
      countWithin crossing xs := by
  rw [← countWithin_pairs crossing xs blank]
  simp only [cutScore, intervalEdges, List.length_map, List.countP_filter, crossing]
  rw [(orderedPairs_perm _).countP_eq]
  congr 1
  apply countP_eq_of_mem
  rintro ⟨i, j⟩ h
  obtain ⟨hij, hj⟩ := mem_pairs.mp h
  have hi := hij.trans hj
  have get (k : ℕ) :
      (xs.map Prod.fst).getD k (0, 0) = (xs.getD k blank).1 :=
    List.getD_map xs blank Prod.fst
  simp only [get, Bool.and_comm]

private theorem withColour_proj (xs : List Edge) (c : ℕ → Bool) :
    (withColour c xs).map Prod.fst = xs := by
  simp [withColour, List.map_map, Function.comp_def]

private theorem cutScore_of_withColour (xs : List Edge) (c : ℕ → Bool) :
    (cutScore (intervalEdges xs) c : ℤ) = countWithin crossing (withColour c xs) := by
  rw [← cutScore_eq_countWithin, withColour_proj]
  congr 1
  unfold cutScore
  apply countP_eq_of_mem
  rintro ⟨i, j⟩ h
  obtain ⟨hij, hj, _⟩ := mem_intervalEdges.mp h
  have hi := hij.trans hj
  have get (v : ℕ) (hv : v < xs.length) :
      ((withColour c xs).getD v blank).2 = c v := by
    rw [List.getD_eq_getElem _ _ (by simpa [withColour] using hv)]
    simp [withColour, List.getElem_zipIdx]
  simp only [get i hi, get j hj]

private def base (q v : ℕ) : ℕ := (2 * q + 5) * v

private theorem base_separated (q : ℕ) {u v : ℕ} (h : u < v) :
    base q u + 2 * q + 3 < base q v := by
  have hm := Nat.mul_le_mul_left (2 * q + 5) h
  rw [Nat.mul_succ] at hm
  unfold base
  omega

private inductive Role where
  | leftLong | rightLong | leftShort | rightShort

private def gadgetBox (q v : ℕ) : Role → ℕ → Edge
  | .leftLong, _ => (base q v, base q v + q + 2)
  | .rightLong, _ => (base q v + q + 2, base q v + 2 * q + 3)
  | .leftShort, i => (base q v + 1 + i, base q v + 1 + i)
  | .rightShort, i => (base q v + q + 3 + i, base q v + q + 3 + i)

private def linkBox (q : ℕ) (e : Edge) : Edge :=
  (base q e.1 + 2 * q + 3, base q e.2)

private theorem gadgetBox_le (q v i : ℕ) (r : Role) :
    (gadgetBox q v r i).1 ≤ (gadgetBox q v r i).2 := by
  cases r <;> simp [gadgetBox] <;> omega

private theorem gadgetBox_bounds (q v i : ℕ) (r : Role) (hi : i < q) :
    base q v ≤ (gadgetBox q v r i).1 ∧
      (gadgetBox q v r i).2 ≤ base q v + 2 * q + 3 := by
  cases r <;> simp [gadgetBox] <;> omega

private theorem gadgetBox_disjoint (q : ℕ) {u v i j : ℕ} (r s : Role)
    (hi : i < q) (hj : j < q) (hne : u ≠ v) :
    overlaps (gadgetBox q u r i) (gadgetBox q v s j) = false := by
  obtain ⟨h₁, h₂⟩ := gadgetBox_bounds q u i r hi
  obtain ⟨h₃, h₄⟩ := gadgetBox_bounds q v j s hj
  rcases lt_or_gt_of_ne hne with h | h <;>
    simp only [overlaps, decide_eq_false_iff_not, not_and] <;>
    have := base_separated q h <;> omega

private def meetsLink (r : Role) (v : ℕ) (e : Edge) : Prop :=
  match r with
  | .leftLong => e.1 < v ∧ v ≤ e.2
  | .rightLong => e.1 ≤ v ∧ v < e.2
  | .leftShort | .rightShort => e.1 < v ∧ v < e.2

private theorem gadgetBox_meetsLink (q v i : ℕ) (r : Role) {e : Edge} (hi : i < q)
    (he : e.1 < e.2) :
    overlaps (gadgetBox q v r i) (linkBox q e) = true ↔ meetsLink r v e := by
  rw [overlaps, decide_eq_true_eq]
  rcases lt_trichotomy v e.1 with h | h | h
  · have hs := base_separated q h
    have ht := base_separated q (h.trans he)
    cases r <;> simp [gadgetBox, linkBox, meetsLink] <;> omega
  · subst v
    have hs := base_separated q he
    cases r <;> simp [gadgetBox, linkBox, meetsLink] <;> omega
  · rcases lt_trichotomy v e.2 with h' | h' | h'
    · have hs := base_separated q h
      have ht := base_separated q h'
      cases r <;> simp [gadgetBox, linkBox, meetsLink] <;> omega
    · subst v
      have hs := base_separated q he
      cases r <;> simp [gadgetBox, linkBox, meetsLink] <;> omega
    · have hs := base_separated q h'
      cases r <;> simp [gadgetBox, linkBox, meetsLink] <;> omega

private def different (a b : Painted) : Bool := a.2 != b.2

private def trueCount {α : Type} (xs : List (α × Bool)) : ℤ :=
  xs.countP Prod.snd

private theorem trueCount_bounds {α : Type} (xs : List (α × Bool)) :
    0 ≤ trueCount xs ∧ trueCount xs ≤ xs.length := by
  unfold trueCount
  exact ⟨by positivity, by exact_mod_cast List.countP_le_length⟩

private theorem countP_different (xs : List Painted) (a : Painted) :
    (xs.countP (different a) : ℤ) =
      if a.2 then (xs.length : ℤ) - trueCount xs else trueCount xs := by
  cases a with
  | mk e b =>
    cases b
    · have hp : different (e, false) = (Prod.snd : Painted → Bool) := by
        funext ⟨x, b⟩
        cases b <;> rfl
      rw [hp]
      rfl
    · have hp : different (e, true) = fun x : Painted => !x.2 := by
        funext ⟨x, b⟩
        cases b <;> rfl
      rw [hp]
      have neg (x : Painted) : decide (¬ x.2 = true) = !x.2 := by cases x.2 <;> rfl
      have he := List.length_eq_countP_add_countP (l := xs) Prod.snd
      simp only [neg] at he
      change (xs.countP (fun x => !x.2) : ℤ) = (xs.length : ℤ) - trueCount xs
      rw [trueCount, he, Nat.cast_add]
      abel

private theorem countBetween_different (xs ys : List Painted) :
    countBetween different xs ys =
      bipartiteScore xs.length ys.length (trueCount xs) (trueCount ys) := by
  induction xs with
  | nil => simp [countBetween, trueCount, bipartiteScore]
  | cons a xs ih =>
    change (ys.countP (different a) : ℤ) + countBetween different xs ys = _
    rw [ih, countP_different]
    cases h : a.2 <;>
      simp [trueCount, bipartiteScore, h] <;> ring

private theorem countWithin_different (xs : List Painted) :
    countWithin different xs = cliqueScore xs.length (trueCount xs) := by
  induction xs with
  | nil => simp [countWithin, trueCount, cliqueScore]
  | cons a xs ih =>
    rw [countWithin, ih, countP_different]
    cases h : a.2 <;>
      simp [trueCount, cliqueScore, h] <;> ring

private theorem countBetween_zero {α : Type} {cut : α → α → Bool} {xs ys : List α}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, cut x y = false) : countBetween cut xs ys = 0 := by
  rw [countBetween_congr (cut' := fun _ _ => false) h]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countBetween]

private def paintGroup (q v : ℕ) (role : Role) (n : ℕ) (colour : ℕ → Bool) : List Painted :=
  (List.range n).map fun i => (gadgetBox q v role i, colour i)

private theorem paintGroup_length (q v n : ℕ) (role : Role) (colour : ℕ → Bool) :
    (paintGroup q v role n colour).length = n := by
  simp [paintGroup]

private theorem mem_paintGroup {q v n : ℕ} {role : Role} {colour : ℕ → Bool} {a : Painted} :
    a ∈ paintGroup q v role n colour ↔
      ∃ i < n, a = (gadgetBox q v role i, colour i) := by
  simp [paintGroup, eq_comm]

private def paintGadget (p q v : ℕ) (colour : Role → ℕ → Bool) : List Painted :=
  paintGroup q v .leftLong p (colour .leftLong) ++
    paintGroup q v .rightLong p (colour .rightLong) ++
    (paintGroup q v .leftShort q (colour .leftShort) ++
      paintGroup q v .rightShort q (colour .rightShort))

private theorem paintGadget_length (p q v : ℕ) (colour : Role → ℕ → Bool) :
    (paintGadget p q v colour).length = 2 * p + 2 * q := by
  simp [paintGadget, paintGroup_length]
  omega

private def paintLinks (q : ℕ) (links : List (Edge × Bool)) : List Painted :=
  links.map fun e => (linkBox q e.1, e.2)

private theorem paintLinks_length (q : ℕ) (links : List (Edge × Bool)) :
    (paintLinks q links).length = links.length := by simp [paintLinks]

private theorem trueCount_paintLinks (q : ℕ) (links : List (Edge × Bool)) :
    trueCount (paintLinks q links) = trueCount links := by
  simp [trueCount, paintLinks, List.countP_map, Function.comp_def]

private def Role.isLong : Role → Bool
  | .leftLong | .rightLong => true
  | .leftShort | .rightShort => false

private def Role.isLeft : Role → Bool
  | .leftLong | .leftShort => true
  | .rightLong | .rightShort => false

private theorem same_gadget_overlap (q v i j : ℕ) (r s : Role) (hi : i < q) (hj : j < q) :
    overlaps (gadgetBox q v r i) (gadgetBox q v s j) =
      (r.isLong && s.isLong ||
        ((r.isLeft == s.isLeft) && (r.isLong || s.isLong || (i == j)))) := by
  apply Bool.eq_iff_iff.mpr
  rw [overlaps, decide_eq_true_eq]
  cases r <;> cases s <;> simp [gadgetBox, Role.isLong, Role.isLeft] <;> omega


private theorem between_groups {q v n m : ℕ} {r s : Role} {f g : ℕ → Bool} {b : Bool}
    (h : ∀ i < n, ∀ j < m, overlaps (gadgetBox q v r i) (gadgetBox q v s j) = b) :
    let xs := paintGroup q v r n f
    let ys := paintGroup q v s m g
    countBetween crossing xs ys =
      if b then bipartiteScore n m (trueCount xs) (trueCount ys) else 0 := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply countBetween_zero
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_paintGroup.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_paintGroup.mp hb
    simp [crossing, h i hi j hj]
  · simp only [↓reduceIte]
    calc
      _ = countBetween different (paintGroup q v r n f) (paintGroup q v s m g) := ?_
      _ = _ := by rw [countBetween_different, paintGroup_length, paintGroup_length]
    apply countBetween_congr
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_paintGroup.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_paintGroup.mp hb
    simp [crossing, different, h i hi j hj]

private theorem within_long_group {q v n : ℕ} {r : Role} {f : ℕ → Bool}
    (h : r.isLong = true) (hn : n ≤ q) :
    let xs := paintGroup q v r n f
    countWithin crossing xs = cliqueScore n (trueCount xs) := by
  dsimp only
  calc
    _ = countWithin different (paintGroup q v r n f) := ?_
    _ = _ := by rw [countWithin_different, paintGroup_length]
  apply countWithin_congr
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := mem_paintGroup.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_paintGroup.mp hb
  simp [crossing, different, same_gadget_overlap q v i j r r (hi.trans_le hn) (hj.trans_le hn), h]

private theorem within_short_group {q v : ℕ} {r : Role} {f : ℕ → Bool} (h : r.isLong = false) :
    countWithin crossing (paintGroup q v r q f) = 0 := by
  apply countWithin_zero
  · intro a ha b hb hne
    obtain ⟨i, hi, rfl⟩ := mem_paintGroup.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_paintGroup.mp hb
    have hij : i ≠ j := fun e => hne (congrArg (fun z => (gadgetBox q v r z, f z)) e)
    simp [crossing, same_gadget_overlap q v i j r r hi hj, h, hij]
  · simp [crossing]

private theorem within_gadget {p q v : ℕ} (hpq : p ≤ q) (f : Role → ℕ → Bool) :
    let x := trueCount (paintGroup q v .leftLong p (f .leftLong))
    let y := trueCount (paintGroup q v .rightLong p (f .rightLong))
    let a := trueCount (paintGroup q v .leftShort q (f .leftShort))
    let b := trueCount (paintGroup q v .rightShort q (f .rightShort))
    countWithin crossing (paintGadget p q v f) =
      cliqueScore (2 * p) (x + y) + bipartiteScore p q x a + bipartiteScore p q y b := by
  dsimp only
  unfold paintGadget
  simp only [countWithin_append, countBetween_add_left, countBetween_add_right,
    within_long_group (r := .leftLong) rfl hpq, within_long_group (r := .rightLong) rfl hpq,
    within_short_group (r := .leftShort) rfl, within_short_group (r := .rightShort) rfl]
  have hg (i j : ℕ) (r s : Role) (hi : i < p) (hj : j < q) :=
    same_gadget_overlap q v i j r s (hi.trans_le hpq) hj
  have hl (i j : ℕ) (hi : i < p) (hj : j < p) :=
    hg i j .leftLong .rightLong hi (hj.trans_le hpq)
  rw [between_groups (r := .leftLong) (s := .rightLong) (b := true)
      (by intro i hi j hj; simpa [Role.isLong] using hl i j hi hj),
    between_groups (r := .leftShort) (s := .rightShort) (b := false)
      (by intro i hi j hj; simpa [Role.isLong, Role.isLeft] using
        same_gadget_overlap q v i j .leftShort .rightShort hi hj),
    between_groups (r := .leftLong) (s := .leftShort) (b := true)
      (by intro i hi j hj; simpa [Role.isLong, Role.isLeft] using
        hg i j .leftLong .leftShort hi hj),
    between_groups (r := .leftLong) (s := .rightShort) (b := false)
      (by intro i hi j hj; simpa [Role.isLong, Role.isLeft] using
        hg i j .leftLong .rightShort hi hj),
    between_groups (r := .rightLong) (s := .leftShort) (b := false)
      (by intro i hi j hj; simpa [Role.isLong, Role.isLeft] using
        hg i j .rightLong .leftShort hi hj),
    between_groups (r := .rightLong) (s := .rightShort) (b := true)
      (by intro i hi j hj; simpa [Role.isLong, Role.isLeft] using
        hg i j .rightLong .rightShort hi hj)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold cliqueScore bipartiteScore
  ring

private theorem between_distinct_gadgets {p q u v : ℕ} (hpq : p ≤ q) (hne : u ≠ v)
    (f g : Role → ℕ → Bool) :
    countBetween crossing (paintGadget p q u f) (paintGadget p q v g) = 0 := by
  have h (r s : Role) {n m : ℕ} {f g : ℕ → Bool} (hn : n ≤ q) (hm : m ≤ q) :
      countBetween crossing (paintGroup q u r n f) (paintGroup q v s m g) = 0 := by
    apply countBetween_zero
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_paintGroup.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_paintGroup.mp hb
    simp [crossing, gadgetBox_disjoint q r s (hi.trans_le hn) (hj.trans_le hm) hne]
  simp [paintGadget, countBetween_add_left, countBetween_add_right, h _ _ hpq hpq,
    h _ _ hpq le_rfl, h _ _ le_rfl hpq, h _ _ le_rfl le_rfl]

private def BoolLinksOrdered (links : List (Edge × Bool)) : Prop :=
  ∀ e ∈ links, e.1.1 < e.1.2

private def meetTest (r : Role) (v : ℕ) (e : Edge) : Bool :=
  match r with
  | .leftLong => decide (e.1 < v ∧ v ≤ e.2)
  | .rightLong => decide (e.1 ≤ v ∧ v < e.2)
  | .leftShort | .rightShort => decide (e.1 < v ∧ v < e.2)

private theorem meetTest_spec (r : Role) (v : ℕ) (e : Edge) :
    meetTest r v e = true ↔ meetsLink r v e := by
  cases r <;> simp [meetTest, meetsLink]

private def incidentLinks (r : Role) (v : ℕ) (links : List (Edge × Bool)) : List (Edge × Bool) :=
  links.filter fun e => meetTest r v e.1

private theorem between_group_links {q v n : ℕ} (r : Role) (f : ℕ → Bool) (hn : n ≤ q)
    (links : List (Edge × Bool)) (hlinks : BoolLinksOrdered links) :
    let xs := paintGroup q v r n f
    let ins := incidentLinks r v links
    countBetween crossing xs (paintLinks q links) =
      bipartiteScore n ins.length (trueCount xs) (trueCount ins) := by
  dsimp only
  have h : countBetween crossing (paintGroup q v r n f) (paintLinks q links) =
      countBetween different (paintGroup q v r n f) (paintLinks q (incidentLinks r v links)) := by
    unfold countBetween
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_paintGroup.mp ha
    simp only [paintLinks, List.countP_map, Function.comp_def]
    simp only [incidentLinks, List.countP_filter]
    congr 1
    apply countP_eq_of_mem
    intro e he
    have ho := gadgetBox_meetsLink q v i r (hi.trans_le hn) (hlinks e he)
    have ht := Bool.eq_iff_iff.mpr (ho.trans (meetTest_spec r v e.1).symm)
    simp only [crossing, different, ht, Bool.and_comm]
  rw [h, countBetween_different, paintLinks_length, paintGroup_length, trueCount_paintLinks]

private theorem gadget_score_formula {p q v : ℕ} (hpq : p ≤ q) (f : Role → ℕ → Bool)
    (links : List (Edge × Bool)) (hlinks : BoolLinksOrdered links) :
    let xs := paintGadget p q v f
    let x := trueCount (paintGroup q v .leftLong p (f .leftLong))
    let y := trueCount (paintGroup q v .rightLong p (f .rightLong))
    let a := trueCount (paintGroup q v .leftShort q (f .leftShort))
    let b := trueCount (paintGroup q v .rightShort q (f .rightShort))
    let L := incidentLinks .leftLong v links
    let R := incidentLinks .rightLong v links
    let M := incidentLinks .leftShort v links
    countWithin crossing xs + countBetween crossing xs (paintLinks q links) =
      vertexScore p q L.length R.length M.length (trueCount L) (trueCount R) (trueCount M)
        x y a b := by
  dsimp only
  rw [within_gadget hpq]
  conv_lhs =>
    arg 2
    rw [paintGadget, countBetween_add_left, countBetween_add_left, countBetween_add_left,
      between_group_links _ _ hpq _ hlinks, between_group_links _ _ hpq _ hlinks,
      between_group_links _ _ le_rfl _ hlinks, between_group_links _ _ le_rfl _ hlinks]
  unfold vertexScore halfScore
  have hEq : incidentLinks .rightShort v links = incidentLinks .leftShort v links := rfl
  rw [hEq]
  abel

private def longCount (m : ℕ) : ℕ := 8 * (m + 1) * (m + 1)

private def shortCount (m : ℕ) : ℕ := 4 * longCount m

private theorem longCount_large (m : ℕ) : 8 * m ≤ longCount m ∧ m * m < longCount m := by
  unfold longCount
  constructor <;> nlinarith

private def tidy (b : Bool) : Role → ℕ → Bool
  | .leftLong | .rightShort => fun _ => b
  | .rightLong | .leftShort => fun _ => !b

private theorem trueCount_constGroup (q v n : ℕ) (r : Role) (b : Bool) :
    trueCount (paintGroup q v r n (fun _ => b)) = if b then (n : ℤ) else 0 := by
  cases b <;> simp [trueCount, paintGroup, List.countP_map, Function.comp_def]

private def contribution (p q v : ℕ) (links : List (Edge × Bool)) (f : Role → ℕ → Bool) : ℤ :=
  countWithin crossing (paintGadget p q v f) +
    countBetween crossing (paintGadget p q v f) (paintLinks q links)

private theorem contribution_tidy (v : ℕ) (links : List (Edge × Bool))
    (hlinks : BoolLinksOrdered links) (f : Role → ℕ → Bool) :
    ∃ b, contribution (longCount links.length) (shortCount links.length) v links f ≤
      contribution (longCount links.length) (shortCount links.length) v links (tidy b) := by
  let m := links.length
  let p := longCount m
  let q := shortCount m
  have hpq : p ≤ q := by dsimp [p, q, shortCount]; omega
  have hpf : (8 : ℤ) * m ≤ p := by exact_mod_cast (longCount_large m).1
  have hq4 : (q : ℤ) = 4 * p := by simp [q, p, shortCount]
  have hi (r : Role) : (incidentLinks r v links).length ≤ m :=
    List.filter_sublist.length_le
  have hi' (r : Role) : ((incidentLinks r v links).length : ℤ) ≤ m := by exact_mod_cast hi r
  have hmul (r s : Role) :
      (p : ℤ) * (incidentLinks r v links).length + (q : ℤ) * (incidentLinks s v links).length ≤
        (p : ℤ) * p := by
    have hp : (0 : ℤ) ≤ p := by positivity
    have hq : (0 : ℤ) ≤ q := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (hi' r) hp
    have h₂ := mul_le_mul_of_nonneg_left (hi' s) hq
    have h₃ := mul_nonneg hp (show 0 ≤ (p : ℤ) - 5 * m by linarith)
    nlinarith only [h₁, h₂, h₃, congrArg (· * (m : ℤ)) hq4]
  have hg (r : Role) (n : ℕ) :
      0 ≤ trueCount (paintGroup q v r n (f r)) ∧
        trueCount (paintGroup q v r n (f r)) ≤ n := by
    simpa [paintGroup_length] using trueCount_bounds (paintGroup q v r n (f r))
  have norm := vertexScore_normalize (hg .leftLong p) (hg .rightLong p)
    (hg .leftShort q) (hg .rightShort q)
    (trueCount_bounds (incidentLinks .leftLong v links))
    (trueCount_bounds (incidentLinks .rightLong v links))
    (trueCount_bounds (incidentLinks .leftShort v links))
    (by linarith only [hi' .leftLong, hq4, hpf, Nat.cast_nonneg (α := ℤ) m])
    (by linarith only [hi' .rightLong, hq4, hpf, Nat.cast_nonneg (α := ℤ) m])
    (hmul .rightLong .leftShort)
  have htrue := gadget_score_formula hpq (v := v) (tidy true) links hlinks
  have hfalse := gadget_score_formula hpq (v := v) (tidy false) links hlinks
  simp only [tidy, Bool.not_true, Bool.not_false, trueCount_constGroup, ↓reduceIte,
    Bool.false_eq_true] at htrue hfalse
  have h :
      contribution p q v links f ≤
        max (contribution p q v links (tidy true)) (contribution p q v links (tidy false)) := by
    unfold contribution
    rw [gadget_score_formula hpq f links hlinks, htrue, hfalse]
    exact norm
  rcases le_total (contribution p q v links (tidy true)) (contribution p q v links (tidy false))
    with htf | hft
  · exact ⟨false, h.trans (max_eq_right htf).le⟩
  · exact ⟨true, h.trans (max_eq_left hft).le⟩

private def paintedGraph (p q : ℕ) (vs : List ℕ) (links : List (Edge × Bool))
    (f : ℕ → Role → ℕ → Bool) : List Painted :=
  vs.flatMap (fun v => paintGadget p q v (f v)) ++ paintLinks q links

private theorem countBetween_flatMap_right {α β : Type} (cut : α → α → Bool)
    (xs : List α) (vs : List β) (f : β → List α) :
    countBetween cut xs (vs.flatMap f) = (vs.map fun v => countBetween cut xs (f v)).sum := by
  induction vs with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [countBetween]
  | cons v vs ih => simp [List.flatMap_cons, countBetween_add_right, ih]

private theorem paintedGraph_score {p q : ℕ} (hpq : p ≤ q) (vs : List ℕ) (hv : vs.Nodup)
    (links : List (Edge × Bool)) (f : ℕ → Role → ℕ → Bool) :
    countWithin crossing (paintedGraph p q vs links f) =
      (vs.map fun v => contribution p q v links (f v)).sum +
        countWithin crossing (paintLinks q links) := by
  induction vs with
  | nil => simp [paintedGraph]
  | cons v vs ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hv
    have hzero : countBetween crossing (paintGadget p q v (f v))
        (vs.flatMap fun u => paintGadget p q u (f u)) = 0 := by
      rw [countBetween_flatMap_right]
      have hmap : (vs.map fun u => countBetween crossing (paintGadget p q v (f v))
            (paintGadget p q u (f u))) = vs.map (fun _ => (0 : ℤ)) := by
        apply List.map_congr_left
        intro u hu
        exact between_distinct_gadgets (u := v) (v := u) hpq (fun h => hnot (h ▸ hu)) (f v) (f u)
      simp [hmap]
    simp only [paintedGraph, List.flatMap_cons, List.append_assoc]
    rw [countWithin_append]
    change _ + countWithin crossing (paintedGraph p q vs links f) + _ = _
    rw [ih hnd, countBetween_add_right, hzero]
    simp [contribution]
    abel

private theorem list_sum_mono {α : Type} {xs : List α} {f g : α → ℤ}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem paintedGraph_normalize (vs : List ℕ) (hv : vs.Nodup)
    (links : List (Edge × Bool)) (hlinks : BoolLinksOrdered links) (f : ℕ → Role → ℕ → Bool) :
    ∃ b : ℕ → Bool, countWithin crossing
        (paintedGraph (longCount links.length) (shortCount links.length) vs links f) ≤
      countWithin crossing
        (paintedGraph (longCount links.length) (shortCount links.length) vs links (tidy ∘ b)) := by
  classical
  let p := longCount links.length
  let q := shortCount links.length
  have hpq : p ≤ q := by dsimp [p, q, shortCount]; omega
  choose b hb using fun v => contribution_tidy v links hlinks (f v)
  refine ⟨b, ?_⟩
  rw [paintedGraph_score hpq vs hv, paintedGraph_score hpq vs hv]
  exact add_le_add (list_sum_mono (xs := vs) fun v _ => hb v) le_rfl

private theorem tidy_internal (p q v : ℕ) (hpq : p ≤ q) (b : Bool) :
    countWithin crossing (paintGadget p q v (tidy b)) =
      (p : ℤ) * p + 2 * p * q := by
  rw [within_gadget hpq]
  cases b <;> simp [tidy, trueCount_constGroup, cliqueScore, bipartiteScore] <;> ring

private def isMiddle (v : ℕ) (e : Edge) : Bool := decide (e.1 < v ∧ v < e.2)

private def leftPort (v : ℕ) (e : Edge × Bool) (b : ℕ → Bool) : ℤ :=
  if v = e.1.2 ∧ b v ≠ e.2 then 1 else 0

private def rightPort (v : ℕ) (e : Edge × Bool) (b : ℕ → Bool) : ℤ :=
  if v = e.1.1 ∧ (!b v) ≠ e.2 then 1 else 0

private theorem tidy_meets_link (p q v : ℕ) (hpq : p ≤ q)
    (b : ℕ → Bool) (e : Edge × Bool) (he : e.1.1 < e.1.2) :
    countBetween crossing (paintGadget p q v (tidy (b v))) (paintLinks q [e]) =
      (if isMiddle v e.1 then (p : ℤ) + q else 0) +
        p * (leftPort v e b + rightPort v e b) := by
  have hs : BoolLinksOrdered [e] := by simpa [BoolLinksOrdered] using he
  unfold paintGadget
  rw [countBetween_add_left, countBetween_add_left, countBetween_add_left,
    between_group_links _ _ hpq _ hs, between_group_links _ _ hpq _ hs,
    between_group_links _ _ le_rfl _ hs, between_group_links _ _ le_rfl _ hs]
  rcases lt_trichotomy v e.1.1 with h | h | h
  · have h' := h.trans he
    cases hb : b v <;> cases hec : e.2 <;>
      simp [tidy, hb, hec, incidentLinks, meetTest, isMiddle, leftPort, rightPort, paintGroup,
        List.countP_map, Function.comp_def, trueCount, bipartiteScore, h.ne, h.not_ge, h.not_gt,
        h'.ne]
  · subst v
    cases hb : b e.1.1 <;> cases hec : e.2 <;>
      simp [tidy, hb, hec, incidentLinks, meetTest, isMiddle, leftPort, rightPort, paintGroup,
        List.countP_map, Function.comp_def, trueCount, bipartiteScore, he, he.ne]
  · rcases lt_trichotomy v e.1.2 with h' | h' | h'
    · cases hb : b v <;> cases hec : e.2 <;>
        simp [tidy, hb, hec, incidentLinks, meetTest, isMiddle, leftPort, rightPort, paintGroup,
          List.countP_map, Function.comp_def, trueCount, bipartiteScore, h, h', h.ne', h'.ne,
          h.le, h'.le]
    · subst v
      cases hb : b e.1.2 <;> cases hec : e.2 <;>
        simp [tidy, hb, hec, incidentLinks, meetTest, isMiddle, leftPort, rightPort, paintGroup,
          List.countP_map, Function.comp_def, trueCount, bipartiteScore, he, he.ne', he.le]
    · have hn := he.trans h'
      cases hb : b v <;> cases hec : e.2 <;>
        simp [tidy, hb, hec, incidentLinks, meetTest, isMiddle, leftPort, rightPort, paintGroup,
          List.countP_map, Function.comp_def, trueCount, bipartiteScore, h'.ne', h'.not_ge,
          h'.not_gt, hn.ne']

private theorem list_sum_add {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; abel

private theorem list_sum_mul {α : Type} (l : List α) (t : ℤ) (f : α → ℤ) :
    (l.map fun x => t * f x).sum = t * (l.map f).sum := by
  induction l <;> simp_all [mul_add]

private theorem list_sum_ite {α : Type} (l : List α) (f : α → Bool) (t : ℤ) :
    (l.map fun x => if f x then t else 0).sum = t * (l.countP f : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih => cases hf : f a <;> simp [ih, hf, mul_add, add_comm]

private theorem list_sum_at {α : Type} [DecidableEq α] {l : List α} (hn : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → ℤ) :
    (l.map fun b => if b = a then f b else 0).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hbl, hnd⟩ := List.nodup_cons.mp hn
    by_cases h : b = a
    · subst b
      have : (l.map fun b => if b = a then f b else 0) = l.map (fun _ => (0 : ℤ)) :=
        List.map_congr_left fun b hb => ite_eq_right (fun h : b = a => hbl (h ▸ hb))
      simp [this]
    · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      simp [h, ih hnd ha']

private def midSpan (vs : List ℕ) (e : Edge) : ℕ := vs.countP fun v => isMiddle v e

private def ports (b : ℕ → Bool) (e : Edge × Bool) : ℤ :=
  (if b e.1.2 ≠ e.2 then 1 else 0) + (if (!b e.1.1) ≠ e.2 then 1 else 0)

private theorem tidy_single_link (p q : ℕ) (hpq : p ≤ q) (vs : List ℕ) (hvs : vs.Nodup)
    (b : ℕ → Bool) (e : Edge × Bool) (he : e.1.1 < e.1.2)
    (hu : e.1.1 ∈ vs) (hv : e.1.2 ∈ vs) :
    (vs.map fun v =>
      countBetween crossing (paintGadget p q v (tidy (b v))) (paintLinks q [e])).sum =
        ((p : ℤ) + q) * midSpan vs e.1 + p * ports b e := by
  have hm := List.map_congr_left (l := vs) (g := fun v =>
      (if isMiddle v e.1 then (p : ℤ) + q else 0) +
        p * (leftPort v e b + rightPort v e b))
    (fun v _ => tidy_meets_link p q v hpq b e he)
  rw [hm, list_sum_add, list_sum_mul, list_sum_ite, list_sum_add]
  unfold midSpan ports leftPort rightPort
  have hL (v : ℕ) : (if v = e.1.2 ∧ b v ≠ e.2 then (1 : ℤ) else 0) =
      if v = e.1.2 then (if b v ≠ e.2 then 1 else 0) else 0 := by
    by_cases h : v = e.1.2 <;> simp [h]
  have hR (v : ℕ) : (if v = e.1.1 ∧ (!b v) ≠ e.2 then (1 : ℤ) else 0) =
      if v = e.1.1 then (if (!b v) ≠ e.2 then 1 else 0) else 0 := by
    by_cases h : v = e.1.1 <;> simp [h]
  simp only [hL, hR, list_sum_at hvs hv, list_sum_at hvs hu]

private theorem countBetween_links_sum (q : ℕ) (xs : List Painted) (links : List (Edge × Bool)) :
    countBetween crossing xs (paintLinks q links) =
      (links.map fun e => countBetween crossing xs (paintLinks q [e])).sum := by
  induction links with
  | nil => exact countBetween_flatMap_right crossing xs ([] : List Unit) (fun _ => [])
  | cons e es ih =>
    have h : paintLinks q (e :: es) = paintLinks q [e] ++ paintLinks q es := rfl
    rw [h, countBetween_add_right, ih]
    rfl

private theorem list_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℤ) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← list_sum_add, ih]

private theorem ports_le (b : ℕ → Bool) (e : Edge × Bool) :
    ports b e ≤ 1 + (if b e.1.1 ≠ b e.1.2 then 1 else 0) := by
  cases h₁ : b e.1.1 <;> cases h₂ : b e.1.2 <;> cases h₃ : e.2 <;>
    simp [ports, h₁, h₂, h₃]

private theorem ports_best (b : ℕ → Bool) (e : Edge) :
    ports b (e, b e.1) = 1 + (if b e.1 ≠ b e.2 then 1 else 0) := by
  cases h₁ : b e.1 <;> cases h₂ : b e.2 <;> simp [ports, h₁, h₂]

private theorem countWithin_nonneg {α : Type} (cut : α → α → Bool) (xs : List α) :
    0 ≤ countWithin cut xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [countWithin]; positivity

private theorem countWithin_le {α : Type} (cut : α → α → Bool) (xs : List α) :
    countWithin cut xs ≤ (xs.length : ℤ) * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : (xs.countP (cut x) : ℤ) ≤ xs.length := by exact_mod_cast List.countP_le_length
    have hn : (0 : ℤ) ≤ xs.length := by positivity
    simp only [countWithin, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [h, hn, ih]

private def groupBoxes (q v : ℕ) (r : Role) (n : ℕ) : List Edge :=
  (List.range n).map (gadgetBox q v r)

private def gadgetBoxes (p q v : ℕ) : List Edge :=
  groupBoxes q v .leftLong p ++ groupBoxes q v .rightLong p ++
    (groupBoxes q v .leftShort q ++ groupBoxes q v .rightShort q)

private def boxes (p q : ℕ) (vs : List ℕ) (links : List Edge) : List Edge :=
  vs.flatMap (gadgetBoxes p q) ++ links.map (linkBox q)

private theorem paintedGraph_proj (p q : ℕ) (vs : List ℕ) (links : List (Edge × Bool))
    (f : ℕ → Role → ℕ → Bool) :
    (paintedGraph p q vs links f).map Prod.fst = boxes p q vs (links.map Prod.fst) := by
  have proj (v : ℕ) : (paintGadget p q v (f v)).map Prod.fst = gadgetBoxes p q v := by
    simp [paintGadget, gadgetBoxes, paintGroup, groupBoxes, List.map_map, Function.comp_def]
  simp [paintedGraph, boxes, paintLinks, List.map_flatMap, List.map_map, Function.comp_def, proj]

private theorem withColour_append (xs ys : List Edge) (c : ℕ → Bool) :
    withColour c (xs ++ ys) =
      withColour c xs ++ withColour (fun i => c (xs.length + i)) ys := by
  unfold withColour
  rw [List.zipIdx_append, List.map_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zipIdx, Nat.add_comm]

private theorem withColour_groupBoxes (q v : ℕ) (r : Role) (n : ℕ) (c : ℕ → Bool) :
    withColour c (groupBoxes q v r n) = paintGroup q v r n c := by
  apply List.ext_getElem
  · simp [withColour, groupBoxes, paintGroup]
  · intro i hi hj
    simp [withColour, groupBoxes, paintGroup, List.getElem_zipIdx]

private theorem withColour_gadgetBoxes (p q v : ℕ) (c : ℕ → Bool) :
    ∃ f, withColour c (gadgetBoxes p q v) = paintGadget p q v f := by
  let f : Role → ℕ → Bool
    | .leftLong => c
    | .rightLong => fun i => c (p + i)
    | .leftShort => fun i => c (p + p + i)
    | .rightShort => fun i => c (p + p + q + i)
  refine ⟨f, ?_⟩
  have hl (r : Role) (n : ℕ) : (groupBoxes q v r n).length = n := by simp [groupBoxes]
  simp [gadgetBoxes, paintGadget, withColour_append, withColour_groupBoxes, hl, f, Nat.add_assoc]

private theorem withColour_gadgetList (p q : ℕ) (vs : List ℕ) (hv : vs.Nodup) (c : ℕ → Bool) :
    ∃ f : ℕ → Role → ℕ → Bool, withColour c (vs.flatMap (gadgetBoxes p q)) =
      vs.flatMap (fun v => paintGadget p q v (f v)) := by
  induction vs generalizing c with
  | nil => exact ⟨fun _ _ _ => false, rfl⟩
  | cons v vs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hv
    obtain ⟨f, hf⟩ := withColour_gadgetBoxes p q v c
    obtain ⟨g, hg⟩ := ih ht (fun i => c ((gadgetBoxes p q v).length + i))
    refine ⟨fun u => if u = v then f else g u, ?_⟩
    simp only [List.flatMap_cons, withColour_append, hf, hg, ↓reduceIte]
    congr 1
    apply List.flatMap_congr
    intro u hu
    have hne : u ≠ v := fun huv => hn (huv ▸ hu)
    simp [hne]

private theorem withColour_boxes (p q : ℕ) (vs : List ℕ) (hv : vs.Nodup) (links : List Edge)
    (c : ℕ → Bool) : ∃ f ls, ls.map Prod.fst = links ∧
      withColour c (boxes p q vs links) = paintedGraph p q vs ls f := by
  let d (i : ℕ) := c ((vs.flatMap (gadgetBoxes p q)).length + i)
  obtain ⟨f, hf⟩ := withColour_gadgetList p q vs hv c
  refine ⟨f, withColour d links, withColour_proj links d, ?_⟩
  simp only [boxes, withColour_append, hf, paintedGraph]
  congr 1
  apply List.ext_getElem
  · simp [paintLinks, withColour]
  · intro i hi hj
    simp [paintLinks, withColour, d, List.getElem_zipIdx]

private theorem boxes_valid {p q : ℕ} {vs : List ℕ} {links : List Edge}
    (hl : ∀ e ∈ links, e.1 < e.2) : ∀ e ∈ boxes p q vs links, e.1 ≤ e.2 := by
  intro e he
  simp only [boxes, List.mem_append, List.mem_flatMap] at he
  rcases he with ⟨v, _, h⟩ | h
  · simp only [gadgetBoxes, groupBoxes, List.mem_append] at h
    rcases h with (h | h) | (h | h) <;>
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h <;> exact gadgetBox_le _ _ _ _
  · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp h
    exact (base_separated q (hl l hl')).le

private def totalSpan (vs : List ℕ) (links : List Edge) : ℕ :=
  (links.map (midSpan vs)).sum

private def cutBound (p q : ℕ) (vs : List ℕ) (links : List Edge) (k : ℕ) : ℕ :=
  vs.length * (p * p + 2 * p * q) + (p + q) * totalSpan vs links + p * (links.length + k)

private theorem tidy_score {p q : ℕ} (hpq : p ≤ q) (vs : List ℕ) (hv : vs.Nodup)
    (ls : List (Edge × Bool)) (hl : BoolLinksOrdered ls)
    (hends : ∀ e ∈ ls, e.1.1 ∈ vs ∧ e.1.2 ∈ vs) (b : ℕ → Bool) :
    countWithin crossing (paintedGraph p q vs ls (tidy ∘ b)) =
      (vs.length : ℤ) * ((p : ℤ) * p + 2 * p * q) +
        ((p : ℤ) + q) * totalSpan vs (ls.map Prod.fst) +
        p * (ls.map (ports b)).sum + countWithin crossing (paintLinks q ls) := by
  rw [paintedGraph_score hpq vs hv]
  simp only [contribution, list_sum_add, Function.comp_def, tidy_internal _ _ _ hpq]
  have hcross :
      (vs.map fun v =>
        countBetween crossing (paintGadget p q v (tidy (b v))) (paintLinks q ls)).sum =
      (ls.map fun e => ((p : ℤ) + q) * midSpan vs e.1 + p * ports b e).sum := by
    have hform : (vs.map fun v =>
        countBetween crossing (paintGadget p q v (tidy (b v))) (paintLinks q ls)) =
        (vs.map fun v =>
          (ls.map fun e => countBetween crossing (paintGadget p q v (tidy (b v)))
            (paintLinks q [e])).sum) :=
      List.map_congr_left fun v _ => countBetween_links_sum q _ ls
    rw [hform, list_sum_swap]
    exact congrArg List.sum (List.map_congr_left fun e he =>
      tidy_single_link p q hpq vs hv b e (hl e he) (hends e he).1 (hends e he).2)
  rw [hcross, list_sum_add ls,
    list_sum_mul ls ((p : ℤ) + q) (fun e => (midSpan vs e.1 : ℤ)),
    list_sum_mul ls (p : ℤ) (ports b)]
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, totalSpan, List.map_map,
    Function.comp_def, Nat.cast_list_sum, List.map_map]
  ring

private theorem port_sum_upper (ls : List (Edge × Bool)) (b : ℕ → Bool) :
    (ls.map (ports b)).sum ≤ (ls.length : ℤ) + cutScore (ls.map Prod.fst) b := by
  induction ls with
  | nil => rfl
  | cons e ls ih =>
    have h := ports_le b e
    cases h₁ : b e.1.1 <;> cases h₂ : b e.1.2 <;>
      simp [cutScore, List.countP_map, Function.comp_def, h₁, h₂] at ih h ⊢ <;> omega

private theorem port_sum_best (links : List Edge) (b : ℕ → Bool) :
    ((links.map fun e => (e, b e.1)).map (ports b)).sum =
      (links.length : ℤ) + cutScore links b := by
  induction links with
  | nil => rfl
  | cons e links ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      ports_best]
    rw [ih]
    cases h₁ : b e.1 <;> cases h₂ : b e.2 <;>
      simp [cutScore, h₁, h₂] <;> omega

private theorem interval_reduction_correct (vs : List ℕ) (hv : vs.Nodup)
    (links : List Edge) (hl : ∀ e ∈ links, e.1 < e.2 ∧ e.1 ∈ vs ∧ e.2 ∈ vs) (k : ℕ)
    (hk : 1 ≤ cutBound (longCount links.length) (shortCount links.length) vs links k) :
    let p := longCount links.length
    let q := shortCount links.length
    let xs := boxes p q vs links
    maxCutIntervalGraphsDec
        (bitEncode ((xs.length, intervalEdges xs, cutBound p q vs links k) : MaxCutInstance)) =
      true ↔ ∃ b : ℕ → Bool, k ≤ cutScore links b := by
  dsimp only
  let p := longCount links.length
  let q := shortCount links.length
  let xs := boxes p q vs links
  let bound := cutBound p q vs links k
  have hpq : p ≤ q := by dsimp [p, q, shortCount]; omega
  have hp : (0 : ℤ) ≤ p := by positivity
  have hvalid := boxes_valid (p := p) (q := q) (vs := vs) (fun e he => (hl e he).1)
  change maxCutIntervalGraphsDec
      (bitEncode ((xs.length, intervalEdges xs, bound) : MaxCutInstance)) = true ↔ _
  classical
  simp only [maxCutIntervalGraphsDec, bitDecode_bitEncode, decide_eq_true_eq, WellFormed,
    MaxCutIntervalGraphsFeasible, intervalEdges_wellFormed, intervalEdges_isIntervalGraph xs hvalid,
    true_and, maxCutFeasible_iff_cutScore]
  constructor
  · rintro ⟨_, c, hc⟩
    obtain ⟨f, ls, hls, hpaint⟩ := withColour_boxes p q vs hv links c
    have hlen : ls.length = links.length := by rw [← hls, List.length_map]
    have hm (e : Edge × Bool) (he : e ∈ ls) := hl e.1 (hls ▸ List.mem_map_of_mem he)
    have hord : BoolLinksOrdered ls := fun e he => (hm e he).1
    obtain ⟨b, hb⟩ := paintedGraph_normalize vs hv ls hord f
    have hcz : (bound : ℤ) ≤ countWithin crossing (paintedGraph p q vs ls f) := by
      rw [← hpaint, ← cutScore_of_withColour]
      exact_mod_cast hc
    rw [hlen] at hb
    rw [tidy_score hpq vs hv ls hord (fun e he => (hm e he).2) b] at hb
    have hports := port_sum_upper ls b
    rw [hls, hlen] at hports
    rw [hls] at hb
    have hsmall := countWithin_le crossing (paintLinks q ls)
    rw [paintLinks_length, hlen] at hsmall
    have hgap : (links.length : ℤ) * links.length < p := by
      exact_mod_cast (longCount_large links.length).2
    refine ⟨b, ?_⟩
    by_contra! h
    have h' : (cutScore links b : ℤ) + 1 ≤ k := by exact_mod_cast h
    have hpen := mul_le_mul_of_nonneg_left hports hp
    have hke := mul_le_mul_of_nonneg_left h' hp
    change countWithin crossing (paintedGraph p q vs ls f) ≤ _ at hb
    push_cast [bound, cutBound] at hcz
    nlinarith only [hcz, hb, hgap, hsmall, hpen, hke]
  · rintro ⟨b, hb⟩
    let ls := links.map fun e => (e, b e.1)
    have hls : ls.map Prod.fst = links := by simp [ls, List.map_map, Function.comp_def]
    have hm (e : Edge × Bool) (he : e ∈ ls) := hl e.1 (hls ▸ List.mem_map_of_mem he)
    let ps := paintedGraph p q vs ls (tidy ∘ b)
    have hps : ps.map Prod.fst = xs := by simp [ps, paintedGraph_proj, hls, xs]
    let c (i : ℕ) := (ps.getD i blank).2
    have hscore : (cutScore (intervalEdges xs) c : ℤ) = countWithin crossing ps := by
      rw [← hps]
      exact cutScore_eq_countWithin ps
    have h := tidy_score hpq vs hv ls (fun e he => (hm e he).1)
      (fun e he => (hm e he).2) b
    rw [hls, port_sum_best links b] at h
    have hnon := countWithin_nonneg crossing (paintLinks q ls)
    have hcut : (bound : ℤ) ≤ (cutScore (intervalEdges xs) c : ℤ) := by
      rw [hscore]
      change _ ≤ countWithin crossing (paintedGraph p q vs ls (tidy ∘ b))
      rw [h]
      have hb' : (p : ℤ) * k ≤ p * cutScore links b := by exact_mod_cast Nat.mul_le_mul_left p hb
      push_cast [bound, cutBound]
      nlinarith only [hnon, hb']
    have hcut' : bound ≤ cutScore (intervalEdges xs) c := by exact_mod_cast hcut
    exact ⟨⟨hk, hcut'.trans List.countP_le_length⟩, c, hcut'⟩

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal

private def conflictBlock (e : Edge) : List Edge :=
  [(e.1 + 2, e.2 + 2), (1, e.1 + 2), (1, e.2 + 2)]

private def sourceLinks (n : ℕ) (es : List Edge) : List Edge :=
  List.replicate (n + 1) (0, 1) ++ ((List.range n).map fun v => (0, v + 2)) ++
    es.flatMap conflictBlock

private def sourceBound (n k : ℕ) (es : List Edge) : ℕ := n + 1 + 2 * es.length + k

private theorem sourceLinks_ordered {n : ℕ} {es : List Edge}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    ∀ e ∈ sourceLinks n es,
      e.1 < e.2 ∧ e.1 ∈ List.range (n + 2) ∧ e.2 ∈ List.range (n + 2) := by
  intro e he
  simp only [sourceLinks, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at he
  simp only [List.mem_range]
  rcases he with (he | ⟨v, hv, rfl⟩) | ⟨l, hl, he⟩
  · obtain rfl := (List.mem_replicate.mp he).2
    simp
  · dsimp
    omega
  · obtain ⟨h₁, h₂⟩ := h l hl
    simp only [conflictBlock, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp <;> omega

private def chosen (n : ℕ) (b : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter fun i => b 0 ≠ b (i + 2)

private def violation (b : ℕ → Bool) (e : Edge) : Bool :=
  (b 0 != b (e.1 + 2)) && (b 0 != b (e.2 + 2))

private theorem conflict_score_le (es : List Edge) (b : ℕ → Bool) :
    cutScore (es.flatMap conflictBlock) b ≤ 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : cutScore (conflictBlock e) b ≤ 2 := by
      cases h₁ : b 1 <;> cases h₂ : b (e.1 + 2) <;> cases h₃ : b (e.2 + 2) <;>
        simp [conflictBlock, cutScore, h₁, h₂, h₃]
    simp only [List.flatMap_cons, cutScore, List.countP_append, List.length_cons] at ih h ⊢
    omega

private theorem conflict_score_exact (es : List Edge) (b : ℕ → Bool) (h : b 0 ≠ b 1) :
    cutScore (es.flatMap conflictBlock) b + 2 * es.countP (violation b) = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hlocal : cutScore (conflictBlock e) b + 2 * (violation b e).toNat = 2 := by
      cases h₀ : b 0 <;> cases h₁ : b 1 <;> cases h₂ : b (e.1 + 2) <;>
        cases h₃ : b (e.2 + 2) <;> simp_all [conflictBlock, cutScore, violation]
    have hscore : cutScore ((e :: es).flatMap conflictBlock) b =
        cutScore (conflictBlock e) b + cutScore (es.flatMap conflictBlock) b := by
      simp only [cutScore, List.flatMap_cons, List.countP_append]
    have hcount : (e :: es).countP (violation b) =
        es.countP (violation b) + (violation b e).toNat := by
      cases hv : violation b e <;> simp [hv]
    rw [hscore, hcount, List.length_cons]
    omega

private theorem source_score (n : ℕ) (es : List Edge) (b : ℕ → Bool) :
    cutScore (sourceLinks n es) b =
      (if b 0 ≠ b 1 then n + 1 else 0) + (chosen n b).card +
        cutScore (es.flatMap conflictBlock) b := by
  unfold sourceLinks cutScore
  rw [List.countP_append, List.countP_append, List.countP_replicate, List.countP_map]
  have h : ((List.range n).countP fun v => b 0 != b (v + 2)) = (chosen n b).card := by
    unfold chosen
    rw [← List.toFinset_range, (List.nodup_range (n := n)).card_eq_countP]
    apply countP_eq_of_mem
    intro v _
    cases b 0 <;> cases b (v + 2) <;> rfl
  simpa only [Function.comp_def, bne_iff_ne] using congrArg
    (fun x => (if b 0 ≠ b 1 then n + 1 else 0) + x +
      (es.flatMap conflictBlock).countP (fun e => b e.1 != b e.2)) h

private def IndependentWitness (n k : ℕ) (es : List Edge) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧
    ∀ e ∈ es, ¬ (e.1 ∈ S ∧ e.2 ∈ S)

private theorem source_correct {n k : ℕ} {es : List Edge} :
    (∃ b : ℕ → Bool, sourceBound n k es ≤ cutScore (sourceLinks n es) b) ↔
      IndependentWitness n k es := by
  constructor
  · rintro ⟨b, hb⟩
    have hchosen := Finset.card_le_card (Finset.filter_subset (fun i => b 0 ≠ b (i + 2))
      (Finset.range n))
    rw [Finset.card_range] at hchosen
    change (chosen n b).card ≤ n at hchosen
    rw [source_score] at hb
    have hneq : b 0 ≠ b 1 := by
      intro hn
      have h := conflict_score_le es b
      rw [ite_eq_right (not_not_intro hn)] at hb
      unfold sourceBound at hb
      omega
    have hv := conflict_score_exact es b hneq
    rw [ite_eq_left hneq] at hb
    unfold sourceBound at hb
    let del := ((es.filter (violation b)).map Prod.fst).toFinset
    have hd : del.card ≤ es.countP (violation b) := by
      simpa [del, List.countP_eq_length_filter] using
        List.toFinset_card_le ((es.filter (violation b)).map Prod.fst)
    have hs := Finset.le_card_sdiff del (chosen n b)
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq
      (show k ≤ ((chosen n b) \ del).card by omega)
    refine ⟨S, fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hS hi)).1).1, hSc, ?_⟩
    rintro e hem ⟨h₁, h₂⟩
    obtain ⟨hs₁, hd₁⟩ := Finset.mem_sdiff.mp (hS h₁)
    have hs₂ := (Finset.mem_sdiff.mp (hS h₂)).1
    have hc₁ := (Finset.mem_filter.mp hs₁).2
    have hc₂ := (Finset.mem_filter.mp hs₂).2
    exact hd₁ (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨e, List.mem_filter.mpr ⟨hem, by simp [violation, hc₁, hc₂]⟩, rfl⟩))
  · rintro ⟨S, hS, hcard, hin⟩
    let b (v : ℕ) : Bool := if v = 1 then true else decide (2 ≤ v ∧ v - 2 ∈ S)
    have h₀ : b 0 = false := rfl
    have h₁ : b 1 = true := rfl
    have h₂ (v : ℕ) : b (v + 2) = decide (v ∈ S) := by simp [b]
    have hc : chosen n b = S := by
      ext v
      have hv (hm : v ∈ S) : v < n := Finset.mem_range.mp (hS hm)
      simp [chosen, h₀, h₂, and_iff_right_of_imp hv]
    have hn : es.countP (violation b) = 0 := by
      apply List.countP_eq_zero.mpr
      intro e hem
      simpa [violation, h₀, h₂] using hin e hem
    refine ⟨b, ?_⟩
    have h := conflict_score_exact es b (by rw [h₀, h₁]; decide)
    rw [hn] at h
    rw [source_score, hc, hcard, h₀, h₁]
    simp [sourceBound]
    omega

private theorem independentWitness_iff {n k : ℕ} {bits : List Bool}
    (hbits : bits.length = (pairs n).length) :
    IndependentWitness n k (CliqueCorrect.edgesOfBits n bits) ↔
      ∃ F, (toGraph n bits).IsNIndepSet k F := by
  classical
  have ha (u v : Fin n) (h : u.val < v.val) :
      (u.val, v.val) ∈ CliqueCorrect.edgesOfBits n bits ↔ (toGraph n bits).Adj u v := by
    simpa [toGraph, ne_of_lt (Fin.lt_def.mpr h)] using
      CliqueCorrect.mem_edges hbits h v.isLt
  constructor
  · rintro ⟨S, hs, hk, hind⟩
    let F := Finset.univ.filter (fun v : Fin n => v.val ∈ S)
    have hF : F.image Fin.val = S := by
      ext x
      constructor
      · rintro h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hv).2
      · intro hx
        refine Finset.mem_image.mpr ⟨⟨x, Finset.mem_range.mp (hs hx)⟩, ?_, rfl⟩
        simpa [F] using hx
    refine ⟨F, ⟨?_, ?_⟩⟩
    · intro u hu v hv hne hadj
      have hu' : u.val ∈ S := (Finset.mem_filter.mp hu).2
      have hv' : v.val ∈ S := (Finset.mem_filter.mp hv).2
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with huv | hvu
      · exact hind _ ((ha u v huv).mpr hadj) ⟨hu', hv'⟩
      · exact hind _ ((ha v u hvu).mpr hadj.symm) ⟨hv', hu'⟩
    · rw [← hk, ← hF, Finset.card_image_of_injective _ Fin.val_injective]
  · rintro ⟨F, hF⟩
    let S := F.image Fin.val
    refine ⟨S, ?_, by simpa [S, Finset.card_image_of_injective _ Fin.val_injective]
      using hF.card_eq, ?_⟩
    · intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr u.isLt
    · rintro ⟨i, j⟩ he ⟨hi, hj⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      have huv := (CliqueCorrect.edge_increasing he).1
      exact hF.isIndepSet hu hv (fun h => huv.ne (congrArg Fin.val h)) ((ha u v huv).mp he)

open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem rawNatLt {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawNatLe {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) :=
  (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem flatMap_if_singleton {α β : Type} (l : List α) (P : α → Bool) (f : α → β) :
    (l.flatMap fun a => if P a then [f a] else []) = (l.filter P).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : P a <;> simp [h, ih]

private theorem rawRangeFromLen {α : Type} [MetaMathlibExt.BitstringEncoding α] {f : α → ℕ}
    (hf : PolyRaw f) (d : ℕ) (h : ∀ a, f a ≤ (bitEncode a).length + d) :
    PolyRaw (fun a => List.range (f a)) := by
  apply PolyRaw.range hf (Polynomial.X + Polynomial.C d)
  simpa using h

private theorem rawIntervalEdges : PolyRaw intervalEdges := by
  let pick (xs : List Edge) (i j : ℕ) : List Edge :=
    if i < j ∧ overlaps (xs.getD i (0, 0)) (xs.getD j (0, 0)) = true then [(i, j)] else []
  let get (s : List Edge × ℕ) : Edge := s.1.getD s.2 (0, 0)
  have hg : PolyRaw get := by
    have select := polyFrameAt polyAfterFrame polyFirstFrame
    have htest := polyFrameLt polyAfterFrame polyFirstFrame
    refine ⟨_, polyIte htest select (polyConst (bitEncode ((0, 0) : Edge))), ?_⟩
    rintro ⟨xs, j⟩
    have hlt := frameLt_decode (bitDecode_bitEncode xs) (bitEncode j)
    simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit]
    rw [hlt, PolyRaw.encode_nat, Computability.decode_encodeNat]
    change (if decide (j < xs.length) then _ else _) = bitEncode (xs.getD j (0, 0))
    by_cases hj : j < xs.length
    · simp only [hj, decide_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ hj]
      unfold frameAt
      rw [PolyRaw.encode_list, undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
      simp [List.getElem?_eq_getElem hj]
    · simp [hj, PolyRaw.encode_pair]
  have hrow : PolyRaw (fun s : (List Edge × ℕ) × ℕ => pick s.1.1 s.1.2 s.2) := by
    have hx := (PolyRaw.fst : PolyRaw (fun s : (List Edge × ℕ) × ℕ => s.1)).comp hg
    have hxs := (PolyRaw.fst : PolyRaw (fun s : (List Edge × ℕ) × ℕ => s.1)).comp PolyRaw.fst
    have hi := (PolyRaw.fst : PolyRaw (fun s : (List Edge × ℕ) × ℕ => s.1)).comp PolyRaw.snd
    have hj := (PolyRaw.snd : PolyRaw (fun s : (List Edge × ℕ) × ℕ => s.2))
    have hy := (hxs.pair hj).comp hg
    have hl := rawNatLe (hx.comp PolyRaw.fst) (hy.comp PolyRaw.snd)
    have hr := rawNatLe (hy.comp PolyRaw.fst) (hx.comp PolyRaw.snd)
    have hc := (rawNatLt hi hj).boolOp (· && ·) (hl.boolOp (· && ·) hr)
    exact (hc.ite (hi.pair hj |>.singleton) PolyRaw.nil).congr
      fun s => by simp [pick, overlaps, get]
  have hout := PolyRaw.listFlatMap
    (f := fun (xs : List Edge) i => (List.range xs.length).flatMap (pick xs i)) PolyRaw.rangeLength
    (PolyRaw.listFlatMap (f := fun s j => pick s.1 s.2 j)
      (PolyRaw.fst.comp PolyRaw.rangeLength) hrow)
  refine hout.congr fun xs => ?_
  unfold intervalEdges orderedPairs
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [List.filter_map, List.filter_filter]
  let ok (j : ℕ) := overlaps (xs.getD i (0, 0)) (xs.getD j (0, 0)) && decide (i < j)
  have hpick (j : ℕ) : pick xs i j = (if ok j then [(i, j)] else []) := by
    simp [pick, ok, and_comm]
  rw [show pick xs i = _ from funext hpick]
  exact flatMap_if_singleton (List.range xs.length) ok (i, ·)

private abbrev Layout := List ℕ × List Edge × ℕ

private def builtInstance (l : Layout) : MaxCutInstance :=
  let p := longCount l.2.1.length
  let q := shortCount l.2.1.length
  let xs := boxes p q l.1 l.2.1
  (xs.length, intervalEdges xs, cutBound p q l.1 l.2.1 l.2.2)

private theorem rawLongCount : PolyRaw (fun m : ℕ => longCount m) :=
  PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 8) PolyRaw.succ) PolyRaw.succ

private theorem rawShortCount : PolyRaw (fun m : ℕ => shortCount m) :=
  PolyRaw.natMul (PolyRaw.const 4) rawLongCount

private theorem rawGroupIndices (short : Bool) :
    PolyRaw (fun ls : List Edge => List.range
      ((if short then shortCount else longCount) ls.length)) := by
  have h : PolyRaw (if short then shortCount else longCount) := by
    cases short
    · exact rawLongCount
    · exact rawShortCount
  apply PolyRaw.range (PolyRaw.length.comp h)
    (Polynomial.C 32 * (Polynomial.X + 1) ^ 2)
  intro ls
  have hlen := PolyRaw.length_le_encode_list ls
  have hm := Nat.mul_le_mul (Nat.succ_le_succ hlen) (Nat.succ_le_succ hlen)
  cases short <;> simp [shortCount, longCount, pow_two] <;> nlinarith only [hm]

private theorem rawBase {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {q v : α → ℕ} (hq : PolyRaw q) (hv : PolyRaw v) :
    PolyRaw (fun a => base (q a) (v a)) :=
  PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hq) (PolyRaw.const 5)) hv

private theorem rawLinkBox {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {q : α → ℕ} {e : α → Edge} (hq : PolyRaw q) (he : PolyRaw e) :
    PolyRaw (fun a => linkBox (q a) (e a)) :=
  (PolyRaw.natAdd (PolyRaw.natAdd (rawBase hq (he.comp PolyRaw.fst))
    (PolyRaw.natMul (PolyRaw.const 2) hq)) (PolyRaw.const 3)).pair
    (rawBase hq (he.comp PolyRaw.snd))

private theorem rawGadgetBox {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {q v i : α → ℕ} (hq : PolyRaw q) (hv : PolyRaw v) (hi : PolyRaw i) (r : Role) :
    PolyRaw (fun a => gadgetBox (q a) (v a) r (i a)) := by
  have hb := rawBase hq hv
  have hc := PolyRaw.natAdd (PolyRaw.natAdd hb hq) (PolyRaw.const 2)
  cases r
  · exact hb.pair hc
  · exact hc.pair (PolyRaw.natAdd (PolyRaw.natAdd hb
      (PolyRaw.natMul (PolyRaw.const 2) hq)) (PolyRaw.const 3))
  · exact (PolyRaw.natAdd (PolyRaw.natAdd hb (PolyRaw.const 1)) hi).pair
      (PolyRaw.natAdd (PolyRaw.natAdd hb (PolyRaw.const 1)) hi)
  · exact (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd hb hq) (PolyRaw.const 3)) hi).pair
      (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd hb hq) (PolyRaw.const 3)) hi)

private theorem rawBoxes :
    PolyRaw (fun l : Layout =>
      boxes (longCount l.2.1.length) (shortCount l.2.1.length) l.1 l.2.1) := by
  have hL : PolyRaw (fun l : Layout => l.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hQ := (hL.comp PolyRaw.length).comp rawShortCount
  have hR (short : Bool) (r : Role) :
      PolyRaw (fun s : Layout × ℕ =>
        groupBoxes (shortCount s.1.2.1.length) s.2 r
          ((if short then shortCount else longCount) s.1.2.1.length)) := by
    unfold groupBoxes
    exact PolyRaw.listMap ((PolyRaw.fst.comp hL).comp (rawGroupIndices short))
      (rawGadgetBox (PolyRaw.fst.comp (PolyRaw.fst.comp hQ))
        (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd r)
  exact (PolyRaw.listFlatMap PolyRaw.fst
      (((hR false .leftLong).append (hR false .rightLong)).append
        ((hR true .leftShort).append (hR true .rightShort)))).append
    (PolyRaw.listMap hL (rawLinkBox (PolyRaw.fst.comp hQ) PolyRaw.snd))

private theorem rawTotalSpan : PolyRaw (fun l : Layout => totalSpan l.1 l.2.1) := by
  let spanList (l : Layout) := l.2.1.flatMap fun e => l.1.filter fun v => isMiddle v e
  have hspan : PolyRaw spanList := by
    have htest : PolyRaw (fun z : (Layout × Edge) × ℕ => isMiddle z.2 z.1.2) :=
      ((rawNatLt (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)) PolyRaw.snd).boolOp (· && ·)
        (rawNatLt PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)))).congr
        fun z => by simp [isMiddle]
    apply PolyRaw.listFlatMap (PolyRaw.snd.comp PolyRaw.fst)
    exact (PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.fst)
      (htest.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun z => by
      simpa using flatMap_if_singleton z.1.1 (fun v => isMiddle v z.2) id
  apply (hspan.comp PolyRaw.length).congr
  intro l
  unfold spanList totalSpan midSpan
  induction l.2.1 with
  | nil => rfl
  | cons e es ih =>
    simp [ih, List.countP_eq_length_filter]

private theorem rawBuildInstance : PolyRaw builtInstance := by
  have hv : PolyRaw (fun l : Layout => l.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hm : PolyRaw (fun l : Layout => l.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length
  have hk : PolyRaw (fun l : Layout => l.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hp := hm.comp rawLongCount
  have hq := hm.comp rawShortCount
  have hInternal := PolyRaw.natMul hv
    (PolyRaw.natAdd (PolyRaw.natMul hp hp)
      (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) hp) hq))
  have hMid := PolyRaw.natMul (PolyRaw.natAdd hp hq) rawTotalSpan
  have hPorts := PolyRaw.natMul hp (PolyRaw.natAdd hm hk)
  exact (rawBoxes.comp PolyRaw.length).pair ((rawBoxes.comp rawIntervalEdges).pair
    (PolyRaw.natAdd (PolyRaw.natAdd hInternal hMid) hPorts))

private abbrev DenseInput := List Bool × (ℕ × List Edge × ℕ × ℕ)

private def inputN (x : DenseInput) : ℕ := min x.1.length x.2.1

private def fromDenseInput (x : DenseInput) : MaxCutInstance :=
  builtInstance (List.range (inputN x + 2), sourceLinks (inputN x) x.2.2.1,
    sourceBound (inputN x) x.2.2.2.1 x.2.2.1)

private theorem rawFromDenseInput : PolyRaw fromDenseInput := by
  have hlen : PolyRaw (fun x : DenseInput => x.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hn0 : PolyRaw (fun x : DenseInput => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hn : PolyRaw inputN := by
    exact ((rawNatLt hlen hn0).ite hlen hn0).congr fun x => by
      dsimp [inputN]
      by_cases h : x.1.length < x.2.1
      · simp [h, min_eq_left h.le]
      · simp [h, min_eq_right (Nat.le_of_not_gt h)]
  have henc (x : DenseInput) : x.1.length ≤ (bitEncode x).length := by
    have h := PolyRaw.length_le_encode_list x.1
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hsize (d : ℕ) : PolyRaw (fun x : DenseInput => List.range (inputN x + d)) :=
    rawRangeFromLen (PolyRaw.natAdd hn (PolyRaw.const d)) d (fun x => by
      have h := (min_le_left x.1.length x.2.1).trans (henc x)
      exact Nat.add_le_add_right h d)
  have hel : PolyRaw (fun x : DenseInput => x.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hk : PolyRaw (fun x : DenseInput => x.2.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hrep : PolyRaw (fun x : DenseInput => List.replicate (inputN x + 1) ((0, 1) : Edge)) :=
    (PolyRaw.listMap (f := fun _ _ => ((0, 1) : Edge)) (hsize 1) (PolyRaw.const _)).congr
      fun x => by simp
  have hvertex : PolyRaw (fun x : DenseInput =>
      (List.range (inputN x)).map fun v => ((0, v + 2) : Edge)) :=
    PolyRaw.listMap (hsize 0)
      ((PolyRaw.const 0).pair (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const 2)))
  have hblock : PolyRaw (fun p : DenseInput × Edge => conflictBlock p.2) := by
    have hu : PolyRaw (fun p : DenseInput × Edge => p.2.1 + 2) :=
      PolyRaw.natAdd (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.const 2)
    have hv : PolyRaw (fun p : DenseInput × Edge => p.2.2 + 2) :=
      PolyRaw.natAdd (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const 2)
    exact (hu.pair hv).cons (((PolyRaw.const 1).pair hu).cons
      (((PolyRaw.const 1).pair hv).singleton))
  have hlinks : PolyRaw (fun x : DenseInput => sourceLinks (inputN x) x.2.2.1) :=
    (hrep.append hvertex).append (PolyRaw.listFlatMap hel hblock)
  have hbound : PolyRaw (fun x : DenseInput => sourceBound (inputN x) x.2.2.2.1 x.2.2.1) :=
    PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd hn (PolyRaw.const 1))
      (PolyRaw.natMul (PolyRaw.const 2) (hel.comp PolyRaw.length))) hk
  exact ((hsize 2).pair (hlinks.pair hbound)).comp rawBuildInstance

private def prepared (x : List Bool) : List Bool :=
  delimit (bitEncode x) ++ CliqueCorrect.cliqueToDensest x

private def intervalCode (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := DenseInput) (prepared x)).elim (0, [], 0) fromDenseInput)

private theorem time_intervalCode : IsPolyTime intervalCode := by
  have hnat := polyCanonical_nat
  have hn := polyDecodable_nat
  have hcanon : PolyCanonical DenseInput := polyCanonical_prod
    (polyCanonical_list polyCanonical_bool) (polyCanonical_prod hnat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hnat hnat))
        (polyCanonical_prod hnat hnat)))
  have hdec : PolyDecodable DenseInput := polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn))
      (polyDecodable_prod hn hn)))
  exact (polyPack polyEncode CliqueReduction.isPolyTime_cliqueToDensest).comp
    ((PolyRaw.decodeElim hcanon hdec rawFromDenseInput (0, [], 0)).comp polyEncode)

private theorem intervalCode_correct (k n : ℕ) (bits : List Bool)
    (hbits : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) = maxCutIntervalGraphsDec (intervalCode (encodeKG k n bits)) := by
  let x := encodeKG k n bits
  let es := CliqueCorrect.edgesOfBits n bits
  have hlen : n ≤ x.length := by simp [x, encodeKG]; omega
  have hx : prepared x = bitEncode ((x, n, es, k, k.choose 2) : DenseInput) := by
    simp only [prepared, x, CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hbits, ↓reduceIte,
      PolyRaw.encode_pair, es]
  have hcode : intervalCode x = bitEncode
      (builtInstance (List.range (n + 2), sourceLinks n es, sourceBound n k es)) := by
    rw [intervalCode, hx, bitDecode_bitEncode]
    simp only [Option.elim, fromDenseInput, inputN, min_eq_right hlen]
  have hEs : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun _ he => CliqueCorrect.edge_increasing he
  have hk : 1 ≤ cutBound (longCount (sourceLinks n es).length)
      (shortCount (sourceLinks n es).length) (List.range (n + 2)) (sourceLinks n es)
      (sourceBound n k es) := by
    have hn : 0 < (List.range (n + 2)).length := by simp
    change 0 < cutBound _ _ _ _ _
    unfold cutBound longCount
    positivity
  apply Bool.eq_iff_iff.mpr
  have hred := interval_reduction_correct _ List.nodup_range _ (sourceLinks_ordered hEs) _ hk
  change maxCutIntervalGraphsDec (bitEncode (builtInstance
    (List.range (n + 2), sourceLinks n es, sourceBound n k es))) = true ↔ _ at hred
  rw [hcode, hred, source_correct, independentWitness_iff hbits]
  change kgDec _ (encodeKG k n bits) = true ↔ _
  rw [kgDec_encodeKG_eq_true]
  simp [hbits]

private theorem intervalCode_isIntervalGraph (k n : ℕ) (bits : List Bool)
    (hbits : bits.length = (pairs n).length) :
    ∃ i : MaxCutInstance, intervalCode (encodeKG k n bits) = bitEncode i ∧
      IsIntervalGraph (edgeGraph i.1 i.2.1) := by
  let x := encodeKG k n bits
  let es := CliqueCorrect.edgesOfBits n bits
  have hlen : n ≤ x.length := by simp [x, encodeKG]; omega
  have hx : prepared x = bitEncode ((x, n, es, k, k.choose 2) : DenseInput) := by
    simp only [prepared, x, CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, hbits, ↓reduceIte,
      PolyRaw.encode_pair, es]
  have hcode : intervalCode x = bitEncode
      (builtInstance (List.range (n + 2), sourceLinks n es, sourceBound n k es)) := by
    rw [intervalCode, hx, bitDecode_bitEncode]
    simp only [Option.elim, fromDenseInput, inputN, min_eq_right hlen]
  have hEs : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun _ he => CliqueCorrect.edge_increasing he
  have hxs : ∀ e ∈ boxes (longCount (sourceLinks n es).length)
      (shortCount (sourceLinks n es).length) (List.range (n + 2)) (sourceLinks n es),
      e.1 ≤ e.2 :=
    boxes_valid fun e he => (sourceLinks_ordered hEs e he).1
  exact ⟨_, hcode, intervalEdges_isIntervalGraph _ hxs⟩

/-- **SAT reduces to MAX CUT on interval graphs, with interval-graph outputs.** There is a
polynomial-time map `reduce` on bit strings such that every bit string `x` is accepted by SAT
exactly when `reduce x` is accepted by MAX CUT on interval graphs, and such that every
`reduce x` is the encoding of a MAXIMUM CUT instance `(n, E, K)` whose graph, on the vertices
`0, ..., n - 1` with the edges listed in `E`, is an interval graph.

For the underlying NP-hardness result: Adhikary, Bose, Mukherjee and Roy (2023). -/
public theorem exists_satDec_reduction_isIntervalGraph :
    ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
      (∀ x, Cslib.CookLevin.satDec x = maxCutIntervalGraphsDec (reduce x)) ∧
      ∀ x, ∃ i : MaxCutInstance, reduce x = bitEncode i ∧
        IsIntervalGraph (edgeGraph i.1 i.2.1) := by
  let source := flipKG ∘ reduceClique
  refine ⟨intervalCode ∘ source,
    (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp time_intervalCode, fun x => ?_,
    fun x => ?_⟩
  · rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
    change indSetDec (source x) = maxCutIntervalGraphsDec (intervalCode (source x))
    cases hx : Cslib.CookLevin.decodeCNF x with
    | none =>
      have h : source x = encodeKG 1 0 [] := by
        simp [source, reduceClique, hx, flipKG, noKG]
      rw [h]
      exact intervalCode_correct 1 0 [] rfl
    | some φ =>
      have h : source x = encodeKG φ.length (occs φ).length ((cliqueBits φ).map not) := by
        simp [source, reduceClique, hx, flipKG, toClique]
      rw [h]
      exact intervalCode_correct _ _ _ (by simp [cliqueBits])
  · change ∃ i : MaxCutInstance, intervalCode (source x) = bitEncode i ∧ _
    cases hx : Cslib.CookLevin.decodeCNF x with
    | none =>
      have h : source x = encodeKG 1 0 [] := by
        simp [source, reduceClique, hx, flipKG, noKG]
      rw [h]
      exact intervalCode_isIntervalGraph 1 0 [] rfl
    | some φ =>
      have h : source x = encodeKG φ.length (occs φ).length ((cliqueBits φ).map not) := by
        simp [source, reduceClique, hx, flipKG, toClique]
      rw [h]
      exact intervalCode_isIntervalGraph _ _ _ (by simp [cliqueBits])

/-- **SAT reduces to MAX CUT on interval graphs.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Adhikary, Bose, Mukherjee and Roy (2023). -/
public theorem satDec_polyManyOneRed_maxCutIntervalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCutIntervalGraphsDec
    := by
  obtain ⟨reduce, hpoly, hdec, -⟩ := exists_satDec_reduction_isIntervalGraph
  exact ⟨reduce, hpoly, hdec⟩

end MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs
