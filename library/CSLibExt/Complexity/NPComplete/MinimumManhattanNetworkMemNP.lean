/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesMemNP
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MINIMUM MANHATTAN NETWORK belongs to NP

Use the terminal coordinates and zero as levels for both axes. After clipping, slide one
nonterminal level at a time to the preceding or following occupied level. Between these
neighbours the total cost is affine, so at least one slide does not increase it. A monotone
rounding need not be continuous: we use connectedness of a covered segment *before* rounding
to find a single network segment along which the rounded path can advance.

For `n` listed terminals this leaves at most `(2n + 1)²` vertices. The certificate lists
network segments, their lengths and pairs of vertices claiming a shortest route. Each
nondiagonal claim must advance along a segment to a claim with smaller remaining distance.
Both lists of pairs can be made duplicate-free. We prove that the verifier runs in polynomial
time by reducing signed comparisons to cross-addition and checking the charges in binary,
without enumerating unit steps.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork

open CoveringPointsByLines renaming realPt → site
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DirectedTwoCommodityIntegralFlow (Reads Checks readSelf readConst unpack)

noncomputable section

private abbrev Pt := ℝ × ℝ
private abbrev Edge := Pt × Pt
private def project (f : ℝ → ℝ) (p : Pt) : Pt := (f p.1, f p.2)
private def cost (N : List Edge) (f : ℝ → ℝ) :=
  (N.map fun s => l1Dist (project f s.1) (project f s.2)).sum

-- All three maps preserve the order, so interpolation of coordinates also interpolates
-- absolute differences (with no assumption that the pairs are written in increasing order).
private theorem cost_linear {f g h : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hh : Monotone h) {u v : ℝ} (e : ∀ x, u * g x + v * h x = (u + v) * f x)
    (N : List Edge) : u * cost N g + v * cost N h = (u + v) * cost N f := by
  have axis (a b : ℝ) : u * |g a - g b| + v * |h a - h b| = (u + v) * |f a - f b| := by
    rcases le_total a b with hab | hab
    · rw [abs_sub_comm, abs_sub_comm (h a), abs_sub_comm (f a),
        abs_of_nonneg (sub_nonneg.mpr (hg hab)), abs_of_nonneg (sub_nonneg.mpr (hh hab)),
        abs_of_nonneg (sub_nonneg.mpr (hf hab))]
      linarith only [e a, e b]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hg hab)), abs_of_nonneg (sub_nonneg.mpr (hh hab)),
        abs_of_nonneg (sub_nonneg.mpr (hf hab))]
      linarith only [e a, e b]
  induction N with
  | nil => simp [cost]
  | cons s N ih =>
    simp only [cost, List.map_cons, List.sum_cons, l1Dist, project] at ih ⊢
    linarith only [ih, axis s.1.1 s.2.1, axis s.1.2 s.2.2]

private theorem compress (N : List Edge) (S T : Finset ℝ) (hs : S ⊆ T) (f : ℝ → ℝ)
    (hf : Monotone f) (fix : ∀ x ∈ S, f x = x) (ran : ∀ x, f x ∈ T)
    (inside : ∀ x ∈ T, ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ x ∈ S, g x = x) ∧ (∀ x, g x ∈ S) ∧ cost N g ≤ cost N f := by
  classical
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    by_cases hT : T ⊆ S
    · exact ⟨f, hf, fix, fun x => hT (ran x), le_rfl⟩
    obtain ⟨t, ht, hts⟩ := Finset.not_subset.mp hT
    obtain ⟨a, ha, b, hb, hat, htb⟩ := inside t ht
    let L := T.filter (· < t)
    let R := T.filter (t < ·)
    have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨hs ha, hat.lt_of_ne (by grind)⟩⟩
    have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hs hb, htb.lt_of_ne (by grind)⟩⟩
    let l := L.max' hL
    let r := R.min' hR
    obtain ⟨hl, hlt⟩ := Finset.mem_filter.mp (L.max'_mem hL)
    obtain ⟨hr, htr⟩ := Finset.mem_filter.mp (R.min'_mem hR)
    change l < t at hlt
    change t < r at htr
    let slide (y x : ℝ) := if f x = t then y else f x
    have mono (y : ℝ) (h₁ : l ≤ y) (h₂ : y ≤ r) : Monotone (slide y) := by
      intro x z hxz
      have h := hf hxz
      unfold slide
      split <;> split
      · exact le_rfl
      · exact h₂.trans (R.min'_le _ (Finset.mem_filter.mpr ⟨ran z, by grind⟩))
      · exact (L.le_max' _ (Finset.mem_filter.mpr ⟨ran x, by grind⟩)).trans h₁
      · exact h
    have ml := mono l le_rfl (hlt.trans htr).le
    have mr := mono r (hlt.trans htr).le le_rfl
    have hc := cost_linear hf ml mr (u := r - t) (v := t - l) (by
      intro x
      unfold slide
      split <;> first | ring1 | (rw [‹f x = t›]; ring)) N
    have good : ∃ y ∈ T.erase t, Monotone (slide y) ∧ cost N (slide y) ≤ cost N f := by
      by_cases h : cost N (slide l) ≤ cost N f
      · exact ⟨l, Finset.mem_erase.mpr ⟨hlt.ne, hl⟩, ml, h⟩
      refine ⟨r, Finset.mem_erase.mpr ⟨htr.ne', hr⟩, mr, ?_⟩
      by_contra! h'
      linarith only [hc, mul_lt_mul_of_pos_left (not_le.mp h) (sub_pos.mpr htr),
        mul_lt_mul_of_pos_left h' (sub_pos.mpr hlt)]
    obtain ⟨y, hy, hm, hcost⟩ := good
    have hse : S ⊆ T.erase t := fun x hx => Finset.mem_erase.mpr ⟨by grind, hs hx⟩
    obtain ⟨g, mg, fg, rg, cg⟩ := ih _ (Finset.erase_ssubset ht) hse (slide y) hm
      (fun x hx => by simp [slide, fix x hx, show x ≠ t by grind])
      (fun x => by
        unfold slide
        split
        · exact hy
        · exact Finset.mem_erase.mpr ⟨by assumption, ran x⟩)
      (fun x hx => inside x (Finset.mem_erase.mp hx).2)
    exact ⟨g, mg, fg, rg, cg.trans hcost⟩

private theorem rounding (N : List Edge) (S : Finset ℝ) (hs : S.Nonempty) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ x ∈ S, g x = x) ∧ (∀ x, g x ∈ S) ∧ cost N g ≤ cost N id := by
  classical
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := S.min'_mem hs
  have hb : b ∈ S := S.max'_mem hs
  have hab : a ≤ b := S.min'_le _ hb
  let clip (x : ℝ) := max a (min x b)
  have hc (x : ℝ) : a ≤ clip x ∧ clip x ≤ b :=
    ⟨le_max_left .., max_le hab (min_le_right ..)⟩
  let coords (s : Edge) := [s.1.1, s.1.2, s.2.1, s.2.2]
  let T := S ∪ ((N.flatMap coords).toFinset.image clip)
  have hT : S ⊆ T := Finset.subset_union_left
  have inside (x : ℝ) (hx : x ∈ T) : ∃ u ∈ S, ∃ v ∈ S, u ≤ x ∧ x ≤ v := by
    refine ⟨a, ha, b, hb, ?_⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨S.min'_le _ h, S.le_max' _ h⟩
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h
    exact hc z
  let L (x : ℝ) := T.filter (· ≤ clip x)
  have ne (x : ℝ) : (L x).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨hT ha, (hc x).1⟩⟩
  let f (x : ℝ) := (L x).max' (ne x)
  have spec (x : ℝ) : f x ∈ T ∧ f x ≤ clip x := Finset.mem_filter.mp ((L x).max'_mem _)
  have hm : Monotone f := fun x y h => (L y).le_max' _ (Finset.mem_filter.mpr
    ⟨(spec x).1, (spec x).2.trans (max_le_max le_rfl (min_le_min h le_rfl))⟩)
  have eq (x : ℝ) (hx : clip x ∈ T) : f x = clip x := le_antisymm (spec x).2
    ((L x).le_max' _ (Finset.mem_filter.mpr ⟨hx, le_rfl⟩))
  have fix (x : ℝ) (hx : x ∈ S) : f x = x := by
    have e : clip x = x := (congrArg (max a) (min_eq_left (S.le_max' x hx))).trans
      (max_eq_right (S.min'_le x hx))
    exact (eq x (e.symm ▸ hT hx : clip x ∈ T)).trans e
  obtain ⟨g, mg, fg, rg, cg⟩ := compress N S T hT f hm fix (fun x => (spec x).1) inside
  refine ⟨g, mg, fg, rg, cg.trans (List.sum_le_sum fun s h => ?_)⟩
  have fe (z : ℝ) (hz : z ∈ coords s) : f z = clip z := eq z (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, h, hz⟩))))
  have bound (x y : ℝ) (hx : x ∈ coords s) (hy : y ∈ coords s) : |f x - f y| ≤ |x - y| := by
    rw [fe x hx, fe y hy]
    simp only [clip, abs_le, le_abs, neg_le]
    grind
  exact add_le_add (bound _ _ (by simp [coords]) (by simp [coords]))
    (bound _ _ (by simp [coords]) (by simp [coords]))

private def Axis (a b : Pt) := a.1 = b.1 ∨ a.2 = b.2

private def Box (a z b : Pt) := z.1 ∈ Set.uIcc a.1 b.1 ∧ z.2 ∈ Set.uIcc a.2 b.2

private theorem box_of_mem {a z b : Pt} (hz : z ∈ segment ℝ a b) : Box a z b := by
  obtain ⟨s, t, hs, ht, he, rfl⟩ := hz
  unfold Box
  rw [← segment_eq_uIcc, ← segment_eq_uIcc]
  exact ⟨⟨s, t, hs, ht, he, rfl⟩, ⟨s, t, hs, ht, he, rfl⟩⟩

private theorem Box.mem {a z b : Pt} (h : Box a z b) (hab : Axis a b) : z ∈ segment ℝ a b := by
  obtain ⟨hx, hy⟩ := h
  rcases hab with h | h
  · rw [h, Set.uIcc_self, Set.mem_singleton_iff] at hx
    rw [← segment_eq_uIcc] at hy
    obtain ⟨s, t, hs, ht, he, ey⟩ := hy
    refine ⟨s, t, hs, ht, he, Prod.ext ?_ ey⟩
    simp only [Prod.fst_add, Prod.smul_fst, h, ← add_smul, he, one_smul, hx]
  · rw [h, Set.uIcc_self, Set.mem_singleton_iff] at hy
    rw [← segment_eq_uIcc] at hx
    obtain ⟨s, t, hs, ht, he, ex⟩ := hx
    refine ⟨s, t, hs, ht, he, Prod.ext ex ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, h, ← add_smul, he, one_smul, hy]

private theorem Box.map {a z b : Pt} (h : Box a z b) {f : ℝ → ℝ} (hf : Monotone f) :
    Box (project f a) (project f z) (project f b) := by
  have m {x y z : ℝ} (hx : z ∈ Set.uIcc x y) : f z ∈ Set.uIcc (f x) (f y) := by
    simp only [Set.mem_uIcc] at *
    exact hx.imp (fun e => ⟨hf e.1, hf e.2⟩) (fun e => ⟨hf e.1, hf e.2⟩)
  exact ⟨m h.1, m h.2⟩

private theorem Box.sub {a b u v z : Pt} (hu : Box a u b) (hv : Box a v b) (h : Box u z v) :
    Box a z b := ⟨Set.uIcc_subset_uIcc hu.1 hv.1 h.1, Set.uIcc_subset_uIcc hu.2 hv.2 h.2⟩

private theorem tri (a z b : Pt) : l1Dist a b ≤ l1Dist a z + l1Dist z b := by
  unfold l1Dist
  linarith only [abs_sub_le a.1 z.1 b.1, abs_sub_le a.2 z.2 b.2]

private theorem dist_eq_iff (a z b : Pt) : l1Dist a b = l1Dist a z + l1Dist z b ↔ Box a z b := by
  have axis (x y w : ℝ) : |x - w| = |x - y| + |y - w| ↔ y ∈ Set.uIcc x w := by
    rw [Set.mem_uIcc, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
    grind
  rw [Box, ← axis, ← axis]
  unfold l1Dist
  constructor
  · intro h
    constructor <;> linarith only [h, abs_sub_le a.1 z.1 b.1, abs_sub_le a.2 z.2 b.2]
  · rintro ⟨hx, hy⟩
    rw [hx, hy]; ring

private def ink (N : List Edge) : Set Pt := ⋃ s ∈ N, segment ℝ s.1 s.2

-- A finite closed cover of a connected set cannot separate two classes of points.
private theorem crossing {N : List Edge} {a b : Pt} (cover : segment ℝ a b ⊆ ink N)
    (P : Pt → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ s ∈ N, ∃ u ∈ segment ℝ s.1 s.2, ∃ z ∈ segment ℝ s.1 s.2,
      P u ∧ ¬ P z ∧ z ∈ segment ℝ a b := by
  classical
  let U (Q : Pt → Prop) := ink (N.filter fun s => decide
    (∃ x ∈ segment ℝ a b, x ∈ segment ℝ s.1 s.2 ∧ Q x))
  have closed (Q : Pt → Prop) : IsClosed (U Q) := by
    unfold U ink
    apply Set.Finite.isClosed_biUnion (List.finite_toSet _)
    intro s _
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hits (Q : Pt → Prop) {x : Pt} (hx : x ∈ segment ℝ a b) (hQ : Q x) : x ∈ U Q := by
    obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.mp (cover hx)
    exact Set.mem_iUnion₂.mpr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true ⟨x, hx, h, hQ⟩⟩, h⟩
  have cov : segment ℝ a b ⊆ U P ∪ U (¬ P ·) := by
    intro x hx
    exact (em (P x)).imp (hits P hx) (hits (¬ P ·) hx)
  obtain ⟨x, hx, hl, hr⟩ := isPreconnected_closed_iff.mp (convex_segment a b).isPreconnected
    _ _ (closed _) (closed _) cov
    ⟨a, left_mem_segment .., hits _ (left_mem_segment ..) ha⟩
    ⟨b, right_mem_segment .., hits _ (right_mem_segment ..) hb⟩
  by_cases h : P x
  · obtain ⟨s, hs, hm⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨hs, hq⟩ := List.mem_filter.mp hs
    obtain ⟨z, hz, hzs, hn⟩ := of_decide_eq_true hq
    exact ⟨s, hs, x, hm, z, hzs, h, hn, hz⟩
  · obtain ⟨s, hs, hm⟩ := Set.mem_iUnion₂.mp hl
    obtain ⟨hs, hq⟩ := List.mem_filter.mp hs
    obtain ⟨u, -, hus, hp⟩ := of_decide_eq_true hq
    exact ⟨s, hs, u, hus, x, hm, hp, h, hx⟩

private def Route (N : List Edge) (a b : Pt) :=
  ∃ w : List Pt, (a :: w).getLast? = some b ∧ IsRectilinearPathIn (ink N) (a :: w) ∧
    pathLength (a :: w) = l1Dist a b

private theorem lower {p q : Pt} {w : List Pt} (he : (p :: w).getLast? = some q) :
    l1Dist p q ≤ pathLength (p :: w) := by
  induction w generalizing p with
  | nil => simp at he; subst q; simp [l1Dist, pathLength]
  | cons r w ih => exact (tri p r q).trans (add_le_add le_rfl (ih he))

-- Skip collapsed legs. On the first remaining leg take a crossing and retain the suffix
-- starting at the point where the projection changes.
private theorem advance {N : List Edge} {p q : Pt} (h : Route N p q) {f : ℝ → ℝ}
    (hne : project f p ≠ project f q) :
    ∃ z, Route N z q ∧ project f z ≠ project f p ∧ Box p z q ∧
      ∃ s ∈ N, ∃ u ∈ segment ℝ s.1 s.2, project f u = project f p ∧ z ∈ segment ℝ s.1 s.2 := by
  obtain ⟨w, he, hw, hd⟩ := h
  induction w generalizing p with
  | nil => exact (hne (congrArg (project f) (Option.some.inj he))).elim
  | cons r w ih =>
    obtain ⟨⟨har, hc⟩, ht⟩ := List.isChain_cons_cons.mp hw
    change (r :: w).getLast? = some q at he
    change l1Dist p r + pathLength (r :: w) = _ at hd
    have e : l1Dist p q = l1Dist p r + l1Dist r q := by linarith [lower he, tri p r q]
    have tail : pathLength (r :: w) = l1Dist r q := by linarith
    have hpr := (dist_eq_iff ..).mp e
    by_cases h : project f r = project f p
    · obtain ⟨z, hz, hn, hb, s, hs, u, hu, eu, hm⟩ := ih (h ▸ hne : project f r ≠ project f q)
        he ht tail
      exact ⟨z, hz, hn.trans_eq h, hpr.sub (by simp [Box]) hb, s, hs, u, hu, eu.trans h, hm⟩
    obtain ⟨s, hs, u, hu, z, hz, eu, hn, hm⟩ := crossing hc (fun x => project f x = project f p)
      rfl h
    have hb := box_of_mem hm
    have hzq : l1Dist z q = l1Dist z r + l1Dist r q := by
      linarith [(dist_eq_iff ..).mpr hb, tri p z q, tri z r q]
    refine ⟨z, ⟨r :: w, he, List.isChain_cons_cons.mpr ⟨⟨?_, ?_⟩, ht⟩, ?_⟩, hn,
      Box.sub (by simp [Box]) hpr hb, s, hs, u, hu, eu, hz⟩
    · simp only [Box, Set.mem_uIcc] at hb
      grind
    · exact ((convex_segment p r).segment_subset hm (right_mem_segment ..)).trans hc
    · change l1Dist z r + pathLength (r :: w) = _
      rw [tail, hzq]

-- An entry (p,q) claims a shortest route. Unless p = q, require a strict step in the
-- rectangle from p to q, supported by one network segment, with a new claim for the rest.
private def Table (T : List Pt) (N R : List Edge) :=
  (∀ p ∈ T, ∀ q ∈ T, ∃ e ∈ R, e.1 = p ∧ e.2 = q) ∧
  ∀ e ∈ R, e.1 = e.2 ∨ ∃ d ∈ R, d.2 = e.2 ∧ d.1 ≠ e.1 ∧ Box e.1 d.1 e.2 ∧
    ∃ s ∈ N, Box s.1 e.1 s.2 ∧ Box s.1 d.1 s.2

private theorem all_routes {T : List Pt} {N R : List Edge}
    (haxis : ∀ s ∈ N, Axis s.1 s.2) (h : Table T N R) : ∀ e ∈ R, Route N e.1 e.2 := by
  classical
  by_contra! hbad
  obtain ⟨e, he, hn⟩ := hbad
  let bad := R.toFinset.filter fun e => ¬Route N e.1 e.2
  obtain ⟨a, ha, hmin⟩ := bad.exists_min_image (fun e => l1Dist e.1 e.2)
    ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hn⟩⟩
  obtain ⟨ham, hna⟩ := Finset.mem_filter.mp ha
  apply hna
  rcases h.2 a (List.mem_toFinset.mp ham) with h | ⟨d, hd, ed, ne, box, s, hs, hu, hv⟩
  · exact ⟨[], by simp [h], by simp [IsRectilinearPathIn], by simp [h, pathLength, l1Dist]⟩
  have eq := (dist_eq_iff ..).mpr box
  have rest : Route N d.1 d.2 := by
    by_contra hn
    have le := hmin d (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hn⟩)
    rw [ed] at le
    have hz : a.1.1 = d.1.1 ∧ a.1.2 = d.1.2 := by
      have hh : |a.1.1 - d.1.1| + |a.1.2 - d.1.2| ≤ 0 := by
        change l1Dist a.1 d.1 ≤ 0
        linarith
      rw [← sub_eq_zero, ← sub_eq_zero (a := a.1.2)]
      constructor <;> apply abs_nonpos_iff.mp <;>
        linarith [abs_nonneg (a.1.1 - d.1.1), abs_nonneg (a.1.2 - d.1.2)]
    exact ne (Prod.ext hz.1 hz.2).symm
  rw [ed] at rest
  obtain ⟨w, he, hw, hlen⟩ := rest
  have hs' := haxis s hs
  refine ⟨d.1 :: w, he, List.isChain_cons_cons.mpr ⟨⟨?_, ?_⟩, hw⟩, ?_⟩
  · simp only [Box, Set.mem_uIcc] at hu hv
    unfold Axis at *
    grind
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨s, hs, (convex_segment s.1 s.2).segment_subset
      (hu.mem hs') (hv.mem hs') hx⟩
  · change l1Dist a.1 d.1 + pathLength (d.1 :: w) = _
    rw [hlen, eq]

private def onGrid (G : Finset Pt) (L : List Edge) :=
  L.length ≤ G.card * G.card ∧ ∀ s ∈ L, s ∈ G ×ˢ G

private theorem grid_table {i : MinimumManhattanNetworkInstance}
    (hf : MinimumManhattanNetworkFeasible i)
    (S : Finset ℝ) (hne : S.Nonempty) (ht : ∀ p ∈ points i, p.1 ∈ S ∧ p.2 ∈ S) :
    ∃ N R : List Edge, onGrid (S ×ˢ S) N ∧ onGrid (S ×ˢ S) R ∧
      (∀ s ∈ N, Axis s.1 s.2) ∧ cost N id ≤ i.2 ∧ Table (points i) N R := by
  classical
  obtain ⟨M, ha, hc, paths⟩ := hf
  obtain ⟨f, hm, fix, ran, cheap⟩ := rounding M S hne
  let F := project f
  let G := S ×ˢ S
  let D := G ×ˢ G
  have mem (p : Pt) : F p ∈ G := Finset.mem_product.mpr ⟨ran _, ran _⟩
  have term (p : Pt) (hp : p ∈ points i) : F p = p :=
    Prod.ext (fix _ (ht _ hp).1) (fix _ (ht _ hp).2)
  let A := M.map fun e => (F e.1, F e.2)
  let N := A.dedup
  let reach (d : Edge) := ∃ p q, F p = d.1 ∧ F q = d.2 ∧ Route M p q
  let R := (D.filter reach).toList
  have nmem (s : Edge) : s ∈ N ↔ ∃ e ∈ M, (F e.1, F e.2) = s := by
    rw [List.mem_dedup, List.mem_map]
  have rmem (d : Edge) : d ∈ R ↔ reach d := by
    rw [Finset.mem_toList, Finset.mem_filter, and_iff_right_of_imp]
    rintro ⟨p, q, hp, hq, -⟩
    exact Finset.mem_product.mpr ⟨hp ▸ mem p, hq ▸ mem q⟩
  have subset : ∀ s ∈ N, s ∈ D := by
    intro s hs
    obtain ⟨e, -, rfl⟩ := (nmem s).mp hs
    exact Finset.mem_product.mpr ⟨mem _, mem _⟩
  refine ⟨N, R, ⟨?_, subset⟩, ⟨?_, fun _ h => (Finset.mem_filter.mp (Finset.mem_toList.mp h)).1⟩,
    ?_, ?_, ?_, ?_⟩
  · have hs : N.toFinset ⊆ D := fun e he => subset e (List.mem_toFinset.mp he)
    have nd : N.Nodup := List.nodup_dedup _
    simpa only [List.toFinset_card_of_nodup nd, Finset.card_product, D, G]
      using Finset.card_le_card hs
  · simpa only [R, Finset.length_toList, D, G, Finset.card_product] using
      (Finset.card_filter_le D reach)
  · intro s hs
    obtain ⟨e, he, rfl⟩ := (nmem s).mp hs
    exact (ha e he).imp (congrArg f) (congrArg f)
  · have le : cost N id ≤ cost A id := by
      apply ((List.dedup_sublist A).map _).sum_le_sum
      intro x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hA : cost A id = cost M f := by simp [A, cost, F, project, Function.comp_def]
    exact le.trans (hA.le.trans (cheap.trans hc))
  · intro p hp q hq
    obtain ⟨w, h₁, h₂, hw, hd⟩ := paths p hp q hq
    refine ⟨(p, q), (rmem _).mpr ⟨p, q, term p hp, term q hq, ?_⟩, rfl, rfl⟩
    cases w with
    | nil => simp at h₁
    | cons r w =>
      have hr : r = p := Option.some.inj h₁
      subst r
      exact ⟨w, h₂, hw, hd⟩
  · intro e he
    obtain ⟨p, q, hp, hq, path⟩ := (rmem e).mp he
    by_cases h : F p = F q
    · exact Or.inl (hp.symm.trans (h.trans hq))
    obtain ⟨z, rest, ne, hb, s, hs, u, hu, eu, hz⟩ := advance path h
    refine Or.inr ⟨(F z, F q), (rmem _).mpr ⟨z, q, rfl, rfl, rest⟩, hq,
      ne.trans_eq hp, ?_, (F s.1, F s.2), (nmem _).mpr ⟨s, hs, rfl⟩, ?_, (box_of_mem hz).map hm⟩
    · rw [← hp, ← hq]
      exact hb.map hm
    · rw [← hp, ← (show F u = F p from eu)]
      exact (box_of_mem hu).map hm

/-! ### The certificate on decoded inputs -/

private abbrev Coord := ℕ × ℕ
private abbrev Vertex := Coord × Coord
private abbrev Row := Vertex × Vertex
private abbrev Cert := List Row × List Row × List ℕ
private abbrev Inst := MinimumManhattanNetworkInstance
private abbrev Bits := List Bool

private def val (x : Coord) : ℝ := ((x.1 : ℤ) - x.2 : ℤ)
private theorem site_apply (x : Vertex) : site x = (val x.1, val x.2) := rfl
private def edge (e : Row) : Edge := (site e.1, site e.2)

-- The third list gives lengths in binary, checked in lockstep with the first list. The
-- middle list contains the routing table; there is no need to encode whole paths.
private def Charge (s : Row) (n : ℕ) :=
  Axis (site s.1) (site s.2) ∧ l1Dist (site s.1) (site s.2) = n

private def Valid (i : Inst) (c : Cert) :=
  WellFormed i ∧ List.Forall₂ Charge c.1 c.2.2 ∧ c.2.2.sum ≤ i.2 ∧
    Table (points i) (c.1.map edge) (c.2.1.map edge)

private theorem charged {N : List Row} {ns : List ℕ} (h : List.Forall₂ Charge N ns) :
    (∀ s ∈ N.map edge, Axis s.1 s.2) ∧ cost (N.map edge) id = ns.sum := by
  induction h with
  | nil => simp [cost]
  | @cons a b l m h _ ih =>
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h'
      · exact h.1
      · exact ih.1 e h'
    · change l1Dist (site a.1) (site a.2) + cost (l.map edge) id = ((b + m.sum : ℕ) : ℝ)
      rw [h.2, ih.2, Nat.cast_add]

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ MinimumManhattanNetworkFeasible i := by
  obtain ⟨hw, hch, hle, ht⟩ := h
  obtain ⟨ha, hc⟩ := charged hch
  refine ⟨hw, c.1.map edge, ha, hc.le.trans (Nat.cast_le.mpr hle), fun p hp q hq => ?_⟩
  obtain ⟨e, he, ep, eq⟩ := ht.1 p hp q hq
  obtain ⟨w, hw, hm, hd⟩ := all_routes ha ht e he
  subst p q
  exact ⟨e.1 :: w, rfl, hw, hm, hd⟩

private def gap (x y : Coord) := (((x.1 : ℤ) - x.2) - ((y.1 : ℤ) - y.2)).natAbs
private def lengthOf (e : Row) := gap e.1.1 e.2.1 + gap e.1.2 e.2.2

private theorem charge_list {N : List Row} (ha : ∀ s ∈ N.map edge, Axis s.1 s.2) :
    List.Forall₂ Charge N (N.map lengthOf) := by
  induction N with
  | nil => exact .nil
  | cons a N ih =>
    refine .cons ⟨ha (edge a) List.mem_cons_self, ?_⟩
      (ih fun s hs => ha s (List.mem_cons_of_mem _ hs))
    simp only [l1Dist, site_apply]
    simp [val, lengthOf, gap]

private theorem bound_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {m n : ℕ} (ha : (bitEncode a).length ≤ m) (hb : (bitEncode b).length ≤ n) :
    (bitEncode (a, b)).length ≤ 2 * m + n + 1 := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit]; omega

private theorem bound_list {α : Type} [BitstringEncoding α] {m : ℕ} (l : List α)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => simp [show bitEncode ([] : List α) = [] from rfl]
  | cons a l ih =>
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_cons, Nat.succ_mul, List.length_append, length_delimit]; omega

private def rows (n : ℕ) := (2 * n + 1) ^ 4
private def rowBits (n : ℕ) := 18 * (n + 9) + 9

private theorem grid_codes {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ p ∈ points i, p.1 ∈ S ∧ p.2 ∈ S) ∧
      ∀ L : List Edge, onGrid (S ×ˢ S) L → ∃ A : List Row, A.map edge = L ∧
        A.length ≤ rows x.length ∧ (bitEncode A).length ≤ rows x.length * rowBits x.length := by
  classical
  let m := x.length + 9
  have size : ∀ a ∈ i.1, (bitEncode a).length ≤ m := CoveringPointsByLines.input_point_length hx
  let coords := (0, 0) :: (i.1.map Prod.fst ++ i.1.map Prod.snd)
  let S := (coords.map val).toFinset
  have hS : S.Nonempty := ⟨val (0, 0), List.mem_toFinset.mpr List.mem_cons_self⟩
  have mem (p : Pt) (hp : p ∈ points i) : p.1 ∈ S ∧ p.2 ∈ S := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have h₁ : a.1 ∈ coords := List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map_of_mem ha))
    have h₂ : a.2 ∈ coords := List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem ha))
    exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem h₁),
      List.mem_toFinset.mpr (List.mem_map_of_mem h₂)⟩
  have code (z : ℝ) (hz : z ∈ S) : ∃ c : Coord, val c = z ∧ (bitEncode c).length ≤ m := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    refine ⟨c, rfl, ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · change 1 ≤ x.length + 9; omega
    rcases List.mem_append.mp hc with h | h <;>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h <;>
      have le := size a ha <;>
      change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _ at le <;>
      rw [List.length_append, length_delimit] at le <;> omega
  choose! enc eq len using code
  let put (p : Pt) := (enc p.1, enc p.2)
  let save (e : Edge) := (put e.1, put e.2)
  have vert (p : Pt) (hp : p ∈ S ×ˢ S) : site (put p) = p ∧
      (bitEncode (put p)).length ≤ 2 * m + m + 1 := by
    obtain ⟨h, k⟩ := Finset.mem_product.mp hp
    exact ⟨Prod.ext (eq _ h) (eq _ k), bound_pair (len _ h) (len _ k)⟩
  refine ⟨S, hS, mem, fun L h => ⟨L.map save, ?_, ?_⟩⟩
  · rw [List.map_map, List.map_congr_left (g := id) (by
      intro e he
      obtain ⟨u, v⟩ := Finset.mem_product.mp (h.2 _ he)
      exact Prod.ext (vert _ u).1 (vert _ v).1), List.map_id]
  have card : S.card ≤ 2 * x.length + 1 := by
    apply (List.toFinset_card_le _).trans
    simp only [coords, List.length_map, List.length_cons, List.length_append]
    have := decoded_fst_list_length_le hx
    omega
  have count : (L.map save).length ≤ rows x.length := by
    rw [List.length_map]
    refine h.1.trans ?_
    rw [Finset.card_product, rows, show 4 = 2 + 2 by rfl, pow_add, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul card card) (Nat.mul_le_mul card card)
  refine ⟨count, (bound_list (m := 9 * m + 4) _ ?_).trans (Nat.mul_le_mul count ?_)⟩
  · intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨u, v⟩ := Finset.mem_product.mp (h.2 _ he)
    exact (bound_pair (vert _ u).2 (vert _ v).2).trans (by omega)
  · unfold m rowBits; omega

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MinimumManhattanNetworkFeasible i) :
    ∃ c : Cert, Valid i c ∧ (bitEncode c).length ≤ 5 * (rows x.length * rowBits x.length) + 2 := by
  obtain ⟨S, ne, mem, codes⟩ := grid_codes hx
  obtain ⟨N, R, hn, hr, ha, hc, ht⟩ := grid_table hf S ne mem
  obtain ⟨A, rfl, count, len⟩ := codes N hn
  obtain ⟨B, rfl, -, len'⟩ := codes R hr
  have hch := charge_list ha
  have le : (A.map lengthOf).sum ≤ i.2 := Nat.cast_le (α := ℝ) |>.mp
    ((charged hch).2.symm.le.trans hc)
  refine ⟨(A, B, A.map lengthOf), ⟨hw, hch, le, ht⟩, ?_⟩
  have size : i.2.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj (decode_pair_fields hx).2] at h
    have := length_frames x
    omega
  have lens : (bitEncode (A.map lengthOf)).length ≤ rows x.length * rowBits x.length := by
    refine (bound_list (m := x.length + 1) _ ?_).trans (Nat.mul_le_mul ?_ ?_)
    · intro d hd
      rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le_size ((List.le_sum_of_mem hd).trans le)).trans size
    · rwa [List.length_map]
    · unfold rowBits; omega
  exact (bound_pair len (bound_pair len' lens)).trans (by omega)

/-! ### Checking the certificate in polynomial time -/

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem either {P Q : α → Prop} (h : Checks P) (k : Checks Q) :
    Checks fun a => P a ∨ Q a := by
  classical
  simpa only [not_and_or, not_not] using (h.not.and k.not).not

private theorem someEntry {f : α → List β} {p : α → β → Prop} (h : Reads f)
    (k : Checks fun z : α × β => p z.1 z.2) : Checks fun a => ∃ b ∈ f a, p a b := by
  classical
  simpa only [not_forall, not_not, exists_prop] using
    (h.all (p := fun a b => ¬ p a b) k.not).not

-- Signed coordinates need no canonicalisation. All comparisons reduce to natural-number
-- comparisons after moving the negative parts to the other side.
private theorem leVal {f g : α → Coord} (h : Reads f) (k : Reads g) :
    Checks fun a => val (f a) ≤ val (g a) := by
  have e (x y : Coord) : val x ≤ val y ↔ x.1 + y.2 ≤ y.1 + x.2 := by
    simp only [val, ← Nat.cast_le (α := ℝ), Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    grind
  simp only [e]
  exact (h.fst.add k.snd).le (k.fst.add h.snd)

private theorem eqVal {f g : α → Coord} (h : Reads f) (k : Reads g) :
    Checks fun a => val (f a) = val (g a) := by
  simpa only [le_antisymm_iff] using (leVal h k).and (leVal k h)

private theorem eqSite {f g : α → Vertex} (h : Reads f) (k : Reads g) :
    Checks fun a => site (f a) = site (g a) := by
  simp only [site_apply, Prod.mk.injEq]
  exact (eqVal h.fst k.fst).and (eqVal h.snd k.snd)

private theorem interval {f g r : α → Coord} (h : Reads f) (k : Reads g) (l : Reads r) :
    Checks fun a => val (g a) ∈ Set.uIcc (val (f a)) (val (r a)) := by
  simp only [Set.mem_uIcc]
  exact either ((leVal h k).and (leVal k l)) ((leVal l k).and (leVal k h))

private theorem checkBox {f g r : α → Vertex} (h : Reads f) (k : Reads g) (l : Reads r) :
    Checks fun a => Box (site (f a)) (site (g a)) (site (r a)) :=
  (interval h.fst k.fst l.fst).and (interval h.snd k.snd l.snd)

private theorem checkGap {f g : α → Coord} {r : α → ℕ} (h : Reads f) (k : Reads g) (l : Reads r) :
    Checks fun a => |val (f a) - val (g a)| = (r a : ℝ) := by
  have e (x y : Coord) (n : ℕ) : |val x - val y| = (n : ℝ) ↔
      (x.1 + y.2 ≤ y.1 + x.2 + n ∧ y.1 + x.2 + n ≤ x.1 + y.2) ∨
      (y.1 + x.2 ≤ x.1 + y.2 + n ∧ x.1 + y.2 + n ≤ y.1 + x.2) := by
    rw [abs_eq (Nat.cast_nonneg n)]
    simp only [val, ← Nat.cast_le (α := ℝ), Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    grind
  simp only [e]
  have p := h.fst.add k.snd
  have q := k.fst.add h.snd
  exact either ((p.le (q.add l)).and ((q.add l).le p)) ((q.le (p.add l)).and ((p.add l).le q))

private theorem checkCharge : Checks fun z : Row × ℕ => Charge z.1 z.2 := by
  have e (a b : Pt) (n : ℕ) : Axis a b ∧ l1Dist a b = n ↔
      (a.1 = b.1 ∧ |a.2 - b.2| = n) ∨ (a.2 = b.2 ∧ |a.1 - b.1| = n) := by
    simp only [Axis, l1Dist, or_and_right]
    exact or_congr (and_congr_right fun h => by simp [h]) (and_congr_right fun h => by simp [h])
  simp only [Charge, e]
  have s := readSelf (α := Row × ℕ)
  have p := s.fst.fst
  have q := s.fst.snd
  exact either ((eqVal p.fst q.fst).and (checkGap p.snd q.snd s.snd))
    ((eqVal p.snd q.snd).and (checkGap p.fst q.fst s.snd))

private theorem ex_map {δ γ : Type} {l : List δ} {f : δ → γ} {P : γ → Prop} :
    (∃ x ∈ l.map f, P x) ↔ ∃ y ∈ l, P (f y) := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨_, List.mem_map_of_mem hy, h⟩

private theorem checkSupport : Checks fun a : ((Inst × Cert) × Row) × Row =>
    ∃ b ∈ a.1.1.2.1, Box (site b.1) (site a.1.2.1) (site b.2) ∧
      Box (site b.1) (site a.2.1) (site b.2) := by
  have d := readSelf (α := ((Inst × Cert) × Row) × Row)
  have s := readSelf (α := (((Inst × Cert) × Row) × Row) × Row)
  refine someEntry d.fst.fst.snd.fst ?_
  exact (checkBox s.snd.fst s.fst.fst.snd.fst s.snd.snd).and
    (checkBox s.snd.fst s.fst.snd.fst s.snd.snd)

private theorem checkStep : Checks fun a : (Inst × Cert) × Row =>
    site a.2.1 = site a.2.2 ∨ ∃ d ∈ a.1.2.2.1, site d.2 = site a.2.2 ∧
      site d.1 ≠ site a.2.1 ∧ Box (site a.2.1) (site d.1) (site a.2.2) ∧
      ∃ b ∈ a.1.2.1, Box (site b.1) (site a.2.1) (site b.2) ∧
        Box (site b.1) (site d.1) (site b.2) := by
  have e := readSelf (α := (Inst × Cert) × Row)
  have d := readSelf (α := ((Inst × Cert) × Row) × Row)
  refine either (eqSite e.snd.fst e.snd.snd) (someEntry e.fst.snd.snd.fst ?_)
  exact (eqSite d.snd.snd d.fst.snd.snd).and ((eqSite d.snd.fst d.fst.snd.fst).not.and
    ((checkBox d.fst.snd.fst d.snd.fst d.fst.snd.snd).and checkSupport))

private theorem checkTable : Checks fun a : Inst × Cert =>
    Table (points a.1) (a.2.1.map edge) (a.2.2.1.map edge) := by
  change Checks fun a : Inst × Cert =>
    Table (a.1.1.map site) (a.2.1.map edge) (a.2.2.1.map edge)
  simp only [Table, List.forall_mem_map, ex_map, edge]
  have i := readSelf (α := Inst × Cert)
  refine Checks.and ?_ ?_
  · have p := readSelf (α := (Inst × Cert) × Vertex)
    have q := readSelf (α := ((Inst × Cert) × Vertex) × Vertex)
    have e := readSelf (α := (((Inst × Cert) × Vertex) × Vertex) × Row)
    refine i.fst.fst.all ?_
    refine p.fst.fst.fst.all ?_
    refine someEntry q.fst.fst.snd.snd.fst ?_
    exact (eqSite e.snd.fst e.fst.fst.snd).and (eqSite e.snd.snd e.fst.snd)
  · refine i.snd.snd.fst.all ?_
    exact checkStep

private theorem checkValid : Checks fun a : Inst × Cert => Valid a.1 a.2 := by
  have i := readSelf (α := Inst × Cert)
  have wf : Checks fun a : Inst × Cert => WellFormed a.1 := by
    simpa only [WellFormed, not_le] using (i.fst.snd.le (readConst 0)).not
  exact wf.and ((i.snd.fst.both (p := Charge) i.snd.snd.snd checkCharge).and
    ((i.snd.snd.snd.sum.le i.fst.snd).and checkTable))

end

end

/-! ### Executable verifier -/

open GeometricTravelingSalesman (point toInt)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private def inBox (a z b : Vertex) : Bool :=
  let between (x y t : ℤ) := decide (x ≤ y ∧ y ≤ t ∨ t ≤ y ∧ y ≤ x)
  between (point a).1 (point z).1 (point b).1 && between (point a).2 (point z).2 (point b).2

private def passes (i : Inst) (c : Cert) : Bool :=
  decide (0 < i.2 ∧
    c.1.length = c.2.2.length ∧
    (∀ v ∈ c.1.zip c.2.2,
      ((point v.1.1).1 = (point v.1.2).1 ∨ (point v.1.1).2 = (point v.1.2).2) ∧
        lengthOf v.1 = v.2) ∧ c.2.2.sum ≤ i.2 ∧
    (∀ p ∈ i.1, ∀ q ∈ i.1, ∃ e ∈ c.2.1, point e.1 = point p ∧ point e.2 = point q) ∧
    ∀ e ∈ c.2.1, point e.1 = point e.2 ∨ ∃ d ∈ c.2.1,
      point d.2 = point e.2 ∧ point d.1 ≠ point e.1 ∧ inBox e.1 d.1 e.2 ∧
        ∃ s ∈ c.1, inBox s.1 e.1 s.2 ∧ inBox s.1 d.1 s.2)

private def verify (p : Bits × Bits) : Bool :=
  match bitDecode (α := Inst × Cert) (delimit p.1 ++ p.2) with
  | some a => passes a.1 a.2
  | none => false

private theorem passes_iff (i : Inst) (c : Cert) : passes i c ↔ Valid i c := by
  have d (e : Row) : l1Dist (site e.1) (site e.2) = (lengthOf e : ℝ) := by
    simp only [l1Dist, site_apply]
    simp [val, lengthOf, gap]
  have v (z : Coord) : val z = (toInt z : ℝ) := rfl
  have eq (p q : Vertex) : site p = site q ↔ point p = point q := CoveringPointsByLines.realPt_eq
  have box (a b r : Vertex) : Box (site a) (site b) (site r) ↔ inBox a b r := by
    simp only [Box, site_apply, inBox, point, v, Set.mem_uIcc, Int.cast_le, Bool.and_eq_true]
    exact and_congr decide_eq_true_iff.symm decide_eq_true_iff.symm
  have ch : Charge = fun s : Row => fun n : ℕ =>
      ((point s.1).1 = (point s.2).1 ∨ (point s.1).2 = (point s.2).2) ∧ lengthOf s = n := by
    funext s n
    apply propext
    rw [Charge, d]
    simp only [Axis, site_apply, point, v, Int.cast_inj, Nat.cast_inj]
  simp only [passes, decide_eq_true_eq, Valid, WellFormed, ch, Table,
    show points i = i.1.map site from rfl, List.forall_mem_map, ex_map, edge, ne_eq, eq, box,
    List.forall₂_iff_zip, and_assoc]
  simp only [Prod.forall]

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨r, hr, er⟩ := checkValid
  have coord := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have vertex := polyDecodable_prod coord coord
  have list := polyDecodable_list (polyDecodable_prod vertex vertex)
  have dec : PolyDecodable (Inst × Cert) := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list vertex) polyDecodable_nat)
    (polyDecodable_prod list (polyDecodable_prod list (polyDecodable_list polyDecodable_nat)))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have raw := polyPack (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe)
  apply polyFromRaw (IsPolyTime.combine Bool.and (dec _ raw) (raw.comp hr))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases h : bitDecode (α := Inst × Cert) (delimit x ++ w) with
  | none => rfl
  | some a =>
    simp only [Option.isSome_some, Bool.true_and]
    exact Bool.eq_iff_iff.mpr ((er h).trans (passes_iff a.1 a.2).symm)

/-- **MINIMUM MANHATTAN NETWORK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumManhattanNetwork_mem_NP :
    minimumManhattanNetworkDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 5 * ((C 2 * X + C 1) ^ 4 * (C 18 * (X + C 9) + C 9)) + C 2,
      verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := Inst) x with
    | none => simp [minimumManhattanNetworkDec, hx] at h
    | some i =>
      simp only [minimumManhattanNetworkDec, hx, decide_eq_true_eq] at h
      obtain ⟨c, hc, bound⟩ := complete hx h.1 h.2
      exact ⟨bitEncode c, by simpa [rows, rowBits] using bound, by
        rw [verify, unpack hx (bitDecode_bitEncode c)]
        exact (passes_iff i c).mpr hc⟩
  · rintro ⟨w, -, h⟩
    unfold verify at h
    cases hd : bitDecode (α := Inst × Cert) (delimit x ++ w) with
    | none => simp [hd] at h
    | some a =>
      have hx : bitDecode x = some a.1 := by
        simpa only [firstFrame_delimit] using (decode_pair_fields hd).1
      rw [hd] at h
      simp only [minimumManhattanNetworkDec, hx, decide_eq_true_eq]
      exact sound ((passes_iff a.1 a.2).mp h)

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork
