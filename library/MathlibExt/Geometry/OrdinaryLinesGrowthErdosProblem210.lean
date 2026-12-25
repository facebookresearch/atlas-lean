/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib

/-!
# Ordinary lines: at least half as many as points (Erdős Problem 210)

The construction and proofs are derived here. We work with a finite set sheared so that no two
points have equal first coordinate. In the dual arrangement we count incidences in two ways:
over a full turn to bound the number of points on rich lines, and on a sweep to find long
runs of edges bordered by triangles. Cubic interpolation along these runs gives a covering
by curves of degree at most three. This leaves a large irreducible cubic or a large conic.

* On the cubic, a configuration of secants forces the residual tangent point to occur for
  most points of the set. Counting the resulting ordinary tangents suffices.
* On the conic, we count fractional linear maps by triples of nearby ranks. Products of chord
  involutions force most of the remaining points onto one line. We then count tangents, chords
  and the lines to the exceptional points together.

The final section transfers the estimate back to affine lines in the Euclidean plane.
-/

namespace MathlibExt.Geometry.OrdinaryLines

/-!
## Finite planar point sets and their connecting lines

A point `p = (a, b)` of the plane is dual to the line `y = b - a * m` of the `(m, y)`-plane, and
the primal line `y = m * x + c` is dual to the point `(m, c)`. For a finite set `P` of points with
pairwise distinct abscissas every connecting line is of this form.
-/

/-- Points of the plane, in coordinates. -/
private abbrev Pt := ℝ × ℝ

/-- Height of the line dual to `p` at the abscissa `m`. -/
private def ht (p : Pt) (m : ℝ) : ℝ := p.2 - p.1 * m

/-- The points of `P` on the line `y = v.1 * x + v.2`. -/
private noncomputable def ptsOn (P : Finset Pt) (v : Pt) : Finset Pt := by
  classical exact P.filter fun p => ht p v.1 = v.2

/-- The slope of the line through `p` and `q`. -/
private noncomputable def slp (p q : Pt) : ℝ := (p.2 - q.2) / (p.1 - q.1)

/-- The line through `p` and `q`, as the pair of its slope and intercept. -/
private noncomputable def ln (p q : Pt) : Pt := (slp p q, ht p (slp p q))

/-- The lines through at least two points of `P`. -/
private noncomputable def verts (P : Finset Pt) : Finset Pt := by
  classical exact P.offDiag.image fun x => ln x.1 x.2

/-- The lines through exactly two points of `P`. -/
private noncomputable def ordl (P : Finset Pt) : Finset Pt := by
  classical exact (verts P).filter fun v => (ptsOn P v).card = 2

/-- The points of `P` have pairwise distinct abscissas. -/
private def Gen (P : Finset Pt) : Prop := Set.InjOn Prod.fst (P : Set Pt)

private theorem mem_ptsOn {P : Finset Pt} {v p : Pt} : p ∈ ptsOn P v ↔ p ∈ P ∧ ht p v.1 = v.2 := by
  classical simp [ptsOn]

private theorem Gen.ne {P : Finset Pt} (h : Gen P) {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) :
    p.1 ≠ q.1 := fun e => hpq (h (by exact_mod_cast hp) (by exact_mod_cast hq) e)

private theorem slp_comm (p q : Pt) : slp p q = slp q p := by
  unfold slp
  rw [← neg_sub q.2, ← neg_sub q.1, neg_div_neg_eq]

private theorem ht_eq_iff {p q : Pt} (h : p.1 ≠ q.1) (m : ℝ) : ht p m = ht q m ↔ m = slp p q := by
  unfold ht slp
  rw [eq_div_iff (sub_ne_zero.2 h)]
  constructor <;> intro h <;> linarith

private theorem ht_slp {p q : Pt} (h : p.1 ≠ q.1) : ht p (slp p q) = ht q (slp p q) :=
  (ht_eq_iff h _).2 rfl

private theorem ln_comm {p q : Pt} (h : p.1 ≠ q.1) : ln p q = ln q p := by
  simp only [ln, slp_comm q p, ht_slp h]

/-- Two points with distinct abscissas lie on exactly one line. -/
private theorem eq_ln {p q v : Pt} (h : p.1 ≠ q.1) (hp : ht p v.1 = v.2) (hq : ht q v.1 = v.2) :
    v = ln p q := by
  have := (ht_eq_iff h v.1).1 (hp.trans hq.symm)
  ext
  · exact this
  · simp only [ln, ← this, hp]

private theorem ht_ln_left (p q : Pt) : ht p (ln p q).1 = (ln p q).2 := rfl

private theorem ht_ln_right {p q : Pt} (h : p.1 ≠ q.1) : ht q (ln p q).1 = (ln p q).2 :=
    (ht_slp h).symm

private theorem mem_verts {P : Finset Pt} (hP : Gen P) {v : Pt} :
    v ∈ verts P ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ht p v.1 = v.2 ∧ ht q v.1 = v.2 := by
  classical
  simp only [verts, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, ht_ln_left p q, ht_ln_right (hP.ne hp hq hpq)⟩
  · rintro ⟨p, hp, q, hq, hpq, h1, h2⟩
    exact ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, (eq_ln (hP.ne hp hq hpq) h1 h2).symm⟩

private theorem mem_ordl {P : Finset Pt} {v : Pt} :
    v ∈ ordl P ↔ v ∈ verts P ∧ (ptsOn P v).card = 2 := by
  classical simp [ordl]

private theorem two_le_card_ptsOn {P : Finset Pt} (hP : Gen P) {v : Pt} (hv : v ∈ verts P) :
    2 ≤ (ptsOn P v).card := by
  obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := (mem_verts hP).1 hv
  exact Finset.one_lt_card.2 ⟨p, mem_ptsOn.2 ⟨hp, h1⟩, q, mem_ptsOn.2 ⟨hq, h2⟩, hpq⟩

/-- Counting along a relation that is total on `A` and determines the element of `A`. -/
private theorem card_le_of_rel {α β : Type*} {A : Finset α} {B : Finset β} (R : α → β → Prop)
    (h : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (hR : ∀ a ∈ A, ∀ a' ∈ A, ∀ b, R a b → R a' b → a = a') : A.card ≤ B.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  have : Nonempty β := ⟨(h a₀ ha₀).choose⟩
  choose! f hf hr using h
  exact Finset.card_le_card_of_injOn f hf fun a ha a' ha' e =>
    hR a ha a' ha' (f a) (hr a ha) (e ▸ hr a' ha')

/-!
## Corners of a line arrangement
-/

/-- The abscissas of the vertices on the line dual to `p`. -/
private noncomputable def xs (P : Finset Pt) (p : Pt) : Finset ℝ := by
  classical exact (P.erase p).image (slp p)

private theorem mem_xs {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {s : ℝ} :
    s ∈ xs P p ↔ ∃ q ∈ P, q ≠ p ∧ ht q s = ht p s := by
  classical
  simp only [xs, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨q, ⟨hqp, hq⟩, rfl⟩
    exact ⟨q, hq, hqp, (ht_slp (hP.ne hp hq hqp.symm)).symm⟩
  · rintro ⟨q, hq, hqp, h⟩
    exact ⟨q, ⟨hqp, hq⟩, ((ht_eq_iff (hP.ne hp hq hqp.symm) s).1 h.symm).symm⟩

/-- The point of the line dual to `p` at the abscissa `s`. -/
private def vt (p : Pt) (s : ℝ) : Pt := (s, ht p s)

private theorem vt_mem_verts {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {s : ℝ}
    (hs : s ∈ xs P p) : vt p s ∈ verts P := by
  obtain ⟨q, hq, hqp, h⟩ := (mem_xs hP hp).1 hs
  exact (mem_verts hP).2 ⟨p, hp, q, hq, hqp.symm, rfl, h⟩

private theorem mem_xs_of_verts {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {v : Pt}
    (hv : v ∈ verts P) (h : ht p v.1 = v.2) : v.1 ∈ xs P p := by
  obtain ⟨q, hq, r, hr, hqr, h1, h2⟩ := (mem_verts hP).1 hv
  rw [mem_xs hP hp]
  by_cases e : q = p
  · exact ⟨r, hr, fun e' => hqr (e.trans e'.symm), h2.trans h.symm⟩
  · exact ⟨q, hq, e, h1.trans h.symm⟩

/-- The incidences between lines and vertices of the arrangement. -/
private noncomputable def inc (P : Finset Pt) : Finset (Σ _ : Pt, ℝ) := P.sigma fun p => xs P p

private theorem mem_inc {P : Finset Pt} {i : Σ _ : Pt, ℝ} :
    i ∈ inc P ↔ i.1 ∈ P ∧ i.2 ∈ xs P i.1 := by
  simp [inc]

private theorem card_inc {P : Finset Pt} (hP : Gen P) :
    (inc P).card = ∑ v ∈ verts P, (ptsOn P v).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => vt i.1 i.2) (t := verts P)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · rintro ⟨p, s⟩ hi
      simp only [Finset.mem_filter, mem_inc] at hi
      obtain ⟨⟨hp, hs⟩, rfl⟩ := hi
      exact mem_ptsOn.2 ⟨hp, rfl⟩
    · rintro ⟨p, s⟩ hi ⟨q, t⟩ hj h
      simp only [Finset.mem_filter, mem_inc] at hi hj
      have h1 := congrArg Prod.fst (hi.2.trans hj.2.symm)
      simp only [vt] at h1 h
      subst h h1
      rfl
    · intro p hp
      obtain ⟨hp, h⟩ := mem_ptsOn.1 hp
      refine ⟨⟨p, v.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_inc]
      exact ⟨⟨hp, mem_xs_of_verts hP hp hv h⟩, by ext <;> simp [vt, h]⟩
  · rintro ⟨p, s⟩ hi
    obtain ⟨hp, hs⟩ := mem_inc.1 (Finset.mem_coe.1 hi)
    exact Finset.mem_coe.2 (vt_mem_verts hP hp hs)

/-- `s < t` and the line dual to `p` has no vertex strictly between the abscissas `s`, `t`. -/
private def Nxt (P : Finset Pt) (p : Pt) (s t : ℝ) : Prop := s < t ∧ ∀ u ∈ xs P p, ¬ (s < u ∧ u < t)

private theorem exists_nxt {P : Finset Pt} {p : Pt} {s u : ℝ} (hu : u ∈ xs P p) (hsu : s < u) :
    ∃ t ∈ xs P p, Nxt P p s t := by
  classical
  have hne : ((xs P p).filter fun t => s < t).Nonempty := ⟨u, by simp [hu, hsu]⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1,
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun w hw h => ?_⟩
  exact absurd (Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h.1⟩)) (not_le.2 h.2)

private theorem Nxt.right_unique {P : Finset Pt} {p : Pt} {s t t' : ℝ} (ht : t ∈ xs P p)
    (ht' : t' ∈ xs P p) (h : Nxt P p s t) (h' : Nxt P p s t') : t = t' := by
  rcases lt_trichotomy t t' with e | e | e
  · exact absurd ⟨h.1, e⟩ (h'.2 t ht)
  · exact e
  · exact absurd ⟨h'.1, e⟩ (h.2 t' ht')

private theorem Nxt.left_unique {P : Finset Pt} {p : Pt} {s s' t : ℝ} (hs : s ∈ xs P p)
    (hs' : s' ∈ xs P p) (h : Nxt P p s t) (h' : Nxt P p s' t) : s = s' := by
  rcases lt_trichotomy s s' with e | e | e
  · exact absurd ⟨e, h'.1⟩ (h.2 s' hs')
  · exact e
  · exact absurd ⟨e, h.1⟩ (h'.2 s hs)

/-- `y'` is the line immediately above `y` to the right of the abscissa `s`. -/
private def Up (P : Finset Pt) (s : ℝ) (y y' : Pt) : Prop :=
  y' ∈ P ∧ ht y' s = ht y s ∧ y'.1 < y.1 ∧ ∀ z ∈ P, ht z s = ht y s → z.1 < y.1 → z.1 ≤ y'.1

private theorem Up.injective {P : Finset Pt} (hP : Gen P) {s : ℝ} {y₁ y₂ y' : Pt} (h₁ : y₁ ∈ P)
    (h₂ : y₂ ∈ P) (u₁ : Up P s y₁ y') (u₂ : Up P s y₂ y') : y₁ = y₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (hP.ne h₁ h₂ hne) with e | e
  · exact absurd (u₂.2.2.2 y₁ h₁ (u₁.2.1.symm.trans u₂.2.1) e) (not_le.2 u₁.2.2.1)
  · exact absurd (u₁.2.2.2 y₂ h₂ (u₂.2.1.symm.trans u₁.2.1) e) (not_le.2 u₂.2.2.1)

private theorem exists_up {P : Finset Pt} {s : ℝ} {y z : Pt} (hz : z ∈ P) (h : ht z s = ht y s)
    (hzy : z.1 < y.1) : ∃ y', Up P s y y' := by
  classical
  obtain ⟨m, hm, hmax⟩ := (P.filter fun z => ht z s = ht y s ∧ z.1 < y.1).exists_max_image Prod.fst
    ⟨z, by simp [hz, h, hzy]⟩
  simp only [Finset.mem_filter] at hm hmax
  exact ⟨m, hm.1, hm.2.1, hm.2.2, fun w hw h1 h2 => hmax w ⟨hw, h1, h2⟩⟩

/-- The upper corner at `v` closes a face whose leftmost vertex is the previous vertex on the
lowest-slope line through `v`. -/
private def LU (P : Finset Pt) (v : Pt) : Prop :=
  ∃ y ∈ P, ∃ y' s, ht y v.1 = v.2 ∧ (∀ z ∈ P, ht z v.1 = v.2 → z.1 ≤ y.1) ∧ s ∈ xs P y ∧
    Nxt P y s v.1 ∧ Up P s y y' ∧ Nxt P y' s v.1

/-- The lower corner at `v` closes a face whose leftmost vertex is the previous vertex on the
highest-slope line through `v`. -/
private def LD (P : Finset Pt) (v : Pt) : Prop :=
  ∃ y ∈ P, ∃ y' s, ht y' v.1 = v.2 ∧ (∀ z ∈ P, ht z v.1 = v.2 → y'.1 ≤ z.1) ∧ s ∈ xs P y' ∧
    Nxt P y' s v.1 ∧ Up P s y y' ∧ ∀ u ∈ xs P y, ¬ (s < u ∧ u ≤ v.1)

private theorem ht_sub (p q : Pt) (s t : ℝ) :
    ht p t - ht q t = ht p s - ht q s - (p.1 - q.1) * (t - s) := by
  unfold ht; ring

/-- If `p` is above `q` at `s` and below `q` at `t`, the two lines cross in between. -/
private theorem exists_cross {P : Finset Pt} (hP : Gen P) {p q : Pt} (hp : p ∈ P)
    (hq : q ∈ P) {s t : ℝ}
    (hst : s < t) (h1 : ht q s < ht p s) (h2 : ht p t < ht q t) :
    ∃ u, s < u ∧ u < t ∧ u ∈ xs P p ∧ u ∈ xs P q := by
  have h := ht_sub p q s t
  have hpq : 0 < p.1 - q.1 := by
    by_contra hc
    have : 0 ≤ -(p.1 - q.1) * (t - s) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hne : p ≠ q := fun e => by simp [e] at hpq
  have h1' := hP.ne hp hq hne
  refine ⟨slp p q, ?_, ?_, (mem_xs hP hp).2 ⟨q, hq, hne.symm, (ht_slp h1').symm⟩,
    (mem_xs hP hq).2 ⟨p, hp, hne, ht_slp h1'⟩⟩
  · unfold slp
    rw [lt_div_iff₀ hpq]; unfold ht at h1; linarith
  · unfold slp
    rw [div_lt_iff₀ hpq]; unfold ht at h2; linarith

private theorem ht_lt_of_up {p q : Pt} {s t : ℝ} (h : ht p s = ht q s) (hpq : p.1 < q.1)
    (hst : s < t) :
    ht q t < ht p t := by
  have := ht_sub p q s t
  nlinarith [mul_pos (sub_pos.2 hpq) (sub_pos.2 hst)]

private theorem ht_lt_of_down {p q : Pt} {s t : ℝ} (h : ht p s = ht q s) (hpq : p.1 < q.1)
    (hst : t < s) :
    ht p t < ht q t := by
  have := ht_sub p q s t
  nlinarith [mul_pos (sub_pos.2 hpq) (sub_pos.2 hst)]

open Classical in
/-- Every incidence is the top one at its vertex, or the last one on one of two lines, or accounts
for the upper or lower corner of a unique vertex. -/
private theorem card_inc_le {P : Finset Pt} (hP : Gen P) :
    (inc P).card ≤ (verts P).card + 2 * P.card + ((verts P).filter (LU P)).card +
      ((verts P).filter (LD P)).card := by
  have hsub : inc P ⊆
      (((inc P).filter fun i => ∀ z ∈ P, ht z i.2 = ht i.1 i.2 → i.1.1 ≤ z.1) ∪
        ((inc P).filter fun i => ∀ u ∈ xs P i.1, u ≤ i.2)) ∪
      (((inc P).filter fun i => ∃ y', Up P i.2 i.1 y' ∧ ∀ u ∈ xs P y', u ≤ i.2) ∪
        ((inc P).filter fun i => ∃ y' t, Up P i.2 i.1 y' ∧ t ∈ xs P i.1 ∧ Nxt P i.1 i.2 t ∧
          Nxt P y' i.2 t)) ∪
        ((inc P).filter fun i => ∃ y' t, Up P i.2 i.1 y' ∧ t ∈ xs P y' ∧ Nxt P y' i.2 t ∧
          ∀ u ∈ xs P i.1, ¬ (i.2 < u ∧ u ≤ t)) := by
    rintro ⟨y, s⟩ hi
    simp only [Finset.mem_union, Finset.mem_filter, hi, true_and]
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
    obtain ⟨z, hz, hz1, hz2⟩ := h1
    obtain ⟨y', hy'⟩ := exists_up hz hz1 hz2
    obtain ⟨u, hu, hu'⟩ := h2
    obtain ⟨t, ht, hn⟩ := exists_nxt hu hu'
    obtain ⟨u', hu1, hu2⟩ := h3 y' hy'
    obtain ⟨t', ht', hn'⟩ := exists_nxt hu1 hu2
    rcases le_or_gt t t' with e | e
    · exact h4 y' t hy' ht hn ⟨hn.1, fun w hw h => hn'.2 w hw ⟨h.1, h.2.trans_le e⟩⟩
    · obtain ⟨w, hw, h6, h7⟩ := h5 y' t' hy' ht' hn'
      exact hn.2 w hw ⟨h6, h7.trans_lt e⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have c1 : ((inc P).filter fun i => ∀ z ∈ P, ht z i.2 = ht i.1 i.2 → i.1.1 ≤ z.1).card ≤
      (verts P).card := by
    refine card_le_of_rel (fun i v => vt i.1 i.2 = v) ?_ ?_
    · rintro ⟨y, s⟩ hi
      obtain ⟨hy, hs⟩ := mem_inc.1 (Finset.mem_filter.1 hi).1
      exact ⟨_, vt_mem_verts hP hy hs, rfl⟩
    · rintro ⟨y, s⟩ hi ⟨z, t⟩ hj v h1 h2
      obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
      have e := h1.trans h2.symm
      simp only [vt, Prod.mk.injEq] at e hi' hj'
      obtain ⟨rfl, e⟩ := e
      have hy := (mem_inc.1 hi).1
      have hz := (mem_inc.1 hj).1
      have : y = z := hP (by exact_mod_cast hy) (by exact_mod_cast hz)
        (le_antisymm (hi' z hz e.symm) (hj' y hy e))
      subst this; rfl
  have c2 : ((inc P).filter fun i => ∀ u ∈ xs P i.1, u ≤ i.2).card ≤ P.card := by
    refine card_le_of_rel (fun i p => i.1 = p) ?_ ?_
    · rintro ⟨y, s⟩ hi
      exact ⟨_, (mem_inc.1 (Finset.mem_filter.1 hi).1).1, rfl⟩
    · rintro ⟨y, s⟩ hi ⟨z, t⟩ hj v h1 h2
      obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
      have hs := (mem_inc.1 hi).2
      have ht := (mem_inc.1 hj).2
      simp only at h1 h2 hi' hj' hs ht
      subst h1 h2
      have := le_antisymm (hj' _ hs) (hi' _ ht)
      subst this; rfl
  have c3 : ((inc P).filter fun i => ∃ y', Up P i.2 i.1 y' ∧ ∀ u ∈ xs P y', u ≤ i.2).card ≤
      P.card := by
    refine card_le_of_rel (fun i y' => Up P i.2 i.1 y' ∧ ∀ u ∈ xs P y', u ≤ i.2) ?_ ?_
    · rintro ⟨y, s⟩ hi
      obtain ⟨hi, y', h1, h2⟩ := Finset.mem_filter.1 hi
      exact ⟨y', h1.1, h1, h2⟩
    · rintro ⟨y, s⟩ hi ⟨z, t⟩ hj y' h1 h2
      have hy := mem_inc.1 (Finset.mem_filter.1 hi).1
      have hz := mem_inc.1 (Finset.mem_filter.1 hj).1
      simp only at h1 h2 hy hz
      have m1 : s ∈ xs P y' := (mem_xs hP h1.1.1).2 ⟨y, hy.1, fun e => by
        have := h1.1.2.2.1; simp [e] at this, h1.1.2.1.symm⟩
      have m2 : t ∈ xs P y' := (mem_xs hP h2.1.1).2 ⟨z, hz.1, fun e => by
        have := h2.1.2.2.1; simp [e] at this, h2.1.2.1.symm⟩
      have := le_antisymm (h2.2 _ m1) (h1.2 _ m2)
      subst this
      have := Up.injective hP hy.1 hz.1 h1.1 h2.1
      subst this; rfl
  have c4 : ((inc P).filter fun i => ∃ y' t, Up P i.2 i.1 y' ∧ t ∈ xs P i.1 ∧ Nxt P i.1 i.2 t ∧
          Nxt P y' i.2 t).card ≤ ((verts P).filter (LU P)).card := by
    refine card_le_of_rel (fun i v => ht i.1 v.1 = v.2 ∧ Nxt P i.1 i.2 v.1 ∧
      ∀ z ∈ P, ht z v.1 = v.2 → z.1 ≤ i.1.1) ?_ ?_
    · rintro ⟨y, s⟩ hi
      obtain ⟨hi, y', t, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hi
      obtain ⟨hy, hs⟩ := mem_inc.1 hi
      simp only at h1 h2 h3 h4 hy hs
      have key : ∀ z ∈ P, ht z t = ht y t → z.1 ≤ y.1 := by
        intro z hz e
        by_contra hlt
        push Not at hlt
        have hy't : ht y t < ht y' t := ht_lt_of_up h1.2.1 h1.2.2.1 h3.1
        have hzs : ht y s < ht z s := ht_lt_of_down e.symm hlt h3.1
        obtain ⟨u, hu1, hu2, -, hu4⟩ := exists_cross hP hz h1.1 h3.1
          (by rw [h1.2.1]; exact hzs) (by rw [e]; exact hy't)
        exact h4.2 u hu4 ⟨hu1, hu2⟩
      exact ⟨vt y t, Finset.mem_filter.2 ⟨vt_mem_verts hP hy h2,
        y, hy, y', s, rfl, key, hs, h3, h1, h4⟩, rfl, h3, key⟩
    · rintro ⟨y, s⟩ hi ⟨z, t⟩ hj v h1 h2
      have hy := mem_inc.1 (Finset.mem_filter.1 hi).1
      have hz := mem_inc.1 (Finset.mem_filter.1 hj).1
      simp only at h1 h2 hy hz
      have : y = z := hP (by exact_mod_cast hy.1) (by exact_mod_cast hz.1)
        (le_antisymm (h2.2.2 y hy.1 h1.1) (h1.2.2 z hz.1 h2.1))
      subst this
      have := Nxt.left_unique hy.2 hz.2 h1.2.1 h2.2.1
      subst this; rfl
  have c5 : ((inc P).filter fun i => ∃ y' t, Up P i.2 i.1 y' ∧ t ∈ xs P y' ∧ Nxt P y' i.2 t ∧
          ∀ u ∈ xs P i.1, ¬ (i.2 < u ∧ u ≤ t)).card ≤ ((verts P).filter (LD P)).card := by
    refine card_le_of_rel (fun i v => ∃ y', Up P i.2 i.1 y' ∧ i.2 ∈ xs P y' ∧ ht y' v.1 = v.2 ∧
      Nxt P y' i.2 v.1 ∧ ∀ z ∈ P, ht z v.1 = v.2 → y'.1 ≤ z.1) ?_ ?_
    · rintro ⟨y, s⟩ hi
      obtain ⟨hi, y', t, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hi
      obtain ⟨hy, hs⟩ := mem_inc.1 hi
      simp only at h1 h2 h3 h4 hy hs
      have key : ∀ z ∈ P, ht z t = ht y' t → y'.1 ≤ z.1 := by
        intro z hz e
        by_contra hlt
        push Not at hlt
        have hy't : ht y t < ht y' t := ht_lt_of_up h1.2.1 h1.2.2.1 h3.1
        have hzs : ht z s < ht y' s := ht_lt_of_down e hlt h3.1
        obtain ⟨u, hu1, hu2, hu3, -⟩ := exists_cross hP hy hz h3.1
          (by rw [← h1.2.1]; exact hzs) (by rw [e]; exact hy't)
        exact h4 u hu3 ⟨hu1, hu2.le⟩
      have hs' : s ∈ xs P y' := (mem_xs hP h1.1).2 ⟨y, hy, fun e => by
        have := h1.2.2.1; simp [e] at this, h1.2.1.symm⟩
      exact ⟨vt y' t, Finset.mem_filter.2 ⟨vt_mem_verts hP h1.1 h2,
        y, hy, y', s, rfl, key, hs', h3, h1, h4⟩, y', h1, hs', rfl, h3, key⟩
    · rintro ⟨y, s⟩ hi ⟨z, t⟩ hj v ⟨y', h1⟩ ⟨z', h2⟩
      have hy := mem_inc.1 (Finset.mem_filter.1 hi).1
      have hz := mem_inc.1 (Finset.mem_filter.1 hj).1
      simp only at h1 h2 hy hz
      have : y' = z' := hP (by exact_mod_cast h1.1.1) (by exact_mod_cast h2.1.1)
        (le_antisymm (h1.2.2.2.2 z' h2.1.1 h2.2.2.1) (h2.2.2.2.2 y' h1.1.1 h1.2.2.1))
      subst this
      have := Nxt.left_unique h1.2.1 h2.2.1 h1.2.2.2.1 h2.2.2.2.1
      subst this
      have := Up.injective hP hy.1 hz.1 h1.1 h2.1
      subst this; rfl
  have u1 := Finset.card_union_le
    ((inc P).filter fun i => ∀ z ∈ P, ht z i.2 = ht i.1 i.2 → i.1.1 ≤ z.1)
    ((inc P).filter fun i => ∀ u ∈ xs P i.1, u ≤ i.2)
  have u2 := Finset.card_union_le
    ((inc P).filter fun i => ∃ y', Up P i.2 i.1 y' ∧ ∀ u ∈ xs P y', u ≤ i.2)
    ((inc P).filter fun i => ∃ y' t, Up P i.2 i.1 y' ∧ t ∈ xs P i.1 ∧ Nxt P i.1 i.2 t ∧
          Nxt P y' i.2 t)
  have u3 := Finset.card_union_le
    (((inc P).filter fun i => ∀ z ∈ P, ht z i.2 = ht i.1 i.2 → i.1.1 ≤ z.1) ∪
        ((inc P).filter fun i => ∀ u ∈ xs P i.1, u ≤ i.2))
      (((inc P).filter fun i => ∃ y', Up P i.2 i.1 y' ∧ ∀ u ∈ xs P y', u ≤ i.2) ∪
        ((inc P).filter fun i => ∃ y' t, Up P i.2 i.1 y' ∧ t ∈ xs P i.1 ∧ Nxt P i.1 i.2 t ∧
          Nxt P y' i.2 t))
  omega

/-!
## Triangular faces of a line arrangement
-/

/-- The half-turn of the dual plane, on lines. -/
private def rot (p : Pt) : Pt := (p.1, -p.2)

private theorem rot_rot (p : Pt) : rot (rot p) = p := by simp [rot]

private theorem ht_rot (p : Pt) (m : ℝ) : ht (rot p) m = -ht p (-m) := by simp [ht, rot]; ring

private theorem rot_injective : Function.Injective rot := fun p q h => by
  rw [← rot_rot p, h, rot_rot]

/-- The image of an arrangement under the half-turn of the dual plane. -/
private noncomputable def rotP (P : Finset Pt) : Finset Pt := by classical exact P.image rot

private theorem mem_rotP {P : Finset Pt} {p : Pt} : p ∈ rotP P ↔ rot p ∈ P := by
  classical
  simp only [rotP, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩; rwa [rot_rot]
  · exact fun h => ⟨_, h, rot_rot p⟩

private theorem rot_mem_rotP {P : Finset Pt} {p : Pt} : rot p ∈ rotP P ↔ p ∈ P := by
  rw [mem_rotP, rot_rot]

private theorem rotP_rotP (P : Finset Pt) : rotP (rotP P) = P := by
  ext p; rw [mem_rotP, mem_rotP, rot_rot]

private theorem forall_rotP {P : Finset Pt} {φ : Pt → Prop} :
    (∀ z ∈ rotP P, φ z) ↔ ∀ z ∈ P, φ (rot z) :=
  ⟨fun h z hz => h _ (rot_mem_rotP.2 hz), fun h z hz => by
    simpa [rot_rot] using h _ (mem_rotP.1 hz)⟩

private theorem card_rotP (P : Finset Pt) : (rotP P).card = P.card := by
  classical exact Finset.card_image_of_injective _ rot_injective

private theorem Gen.rotP {P : Finset Pt} (h : Gen P) : Gen (rotP P) := by
  intro p hp q hq e
  have := h (Finset.mem_coe.2 (mem_rotP.1 (Finset.mem_coe.1 hp)))
    (Finset.mem_coe.2 (mem_rotP.1 (Finset.mem_coe.1 hq))) (by simpa [rot] using e)
  exact rot_injective this

private theorem mem_xs_rotP {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {s : ℝ} :
    s ∈ xs (rotP P) (rot p) ↔ -s ∈ xs P p := by
  rw [mem_xs hP.rotP (rot_mem_rotP.2 hp), mem_xs hP hp]
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    refine ⟨rot q, mem_rotP.1 hq, fun e => h1 (by rw [← e, rot_rot]), ?_⟩
    rw [ht_rot] at h2 ⊢
    simp only [neg_neg]; linarith
  · rintro ⟨q, hq, h1, h2⟩
    refine ⟨rot q, rot_mem_rotP.2 hq, fun e => h1 (rot_injective e), ?_⟩
    rw [ht_rot, ht_rot, h2]

private theorem neg_mem_verts_rotP {P : Finset Pt} (hP : Gen P) {v : Pt} :
    -v ∈ verts (rotP P) ↔ v ∈ verts P := by
  rw [mem_verts hP.rotP, mem_verts hP]
  constructor
  · rintro ⟨p, hp, q, hq, h, h1, h2⟩
    refine ⟨rot p, mem_rotP.1 hp, rot q, mem_rotP.1 hq, fun e => h (rot_injective e), ?_, ?_⟩
    · rw [ht_rot]; simp only [Prod.fst_neg, Prod.snd_neg] at h1; linarith
    · rw [ht_rot]; simp only [Prod.fst_neg, Prod.snd_neg] at h2; linarith
  · rintro ⟨p, hp, q, hq, h, h1, h2⟩
    refine ⟨rot p, rot_mem_rotP.2 hp, rot q, rot_mem_rotP.2 hq, fun e => h (rot_injective e),
      ?_, ?_⟩ <;> simp [ht_rot, h1, h2]

private theorem card_verts_rotP {P : Finset Pt} (hP : Gen P) :
    (verts (rotP P)).card = (verts P).card := by
  refine le_antisymm
    (Finset.card_le_card_of_injOn (fun v => -v) (fun v hv => ?_) fun _ _ _ _ h => neg_injective h)
    (Finset.card_le_card_of_injOn (fun v => -v) (fun v hv => ?_) fun _ _ _ _ h => neg_injective h)
  · exact Finset.mem_coe.2 ((neg_mem_verts_rotP hP).1 (by simpa using hv))
  · exact Finset.mem_coe.2 ((neg_mem_verts_rotP hP).2 (by simpa using hv))

private theorem card_inc_rotP {P : Finset Pt} (hP : Gen P) : (inc P).card ≤
    (inc (rotP P)).card := by
  refine Finset.card_le_card_of_injOn (fun i => ⟨rot i.1, -i.2⟩) (fun i hi => ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_inc.1 (Finset.mem_coe.1 hi)
    exact Finset.mem_coe.2 (mem_inc.2 ⟨rot_mem_rotP.2 h1,
      (mem_xs_rotP hP h1).2 (by simpa using h2)⟩)
  · rintro ⟨p, s⟩ - ⟨q, t⟩ - h
    simp only [Sigma.mk.injEq, neg_inj, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [rot_injective h1, h2]

private theorem nxt_rotP {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {s t : ℝ} :
    Nxt (rotP P) (rot p) s t ↔ Nxt P p (-t) (-s) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, fun u hu h => h2 (-u) ((mem_xs_rotP hP hp).2 (by simpa using hu)) ?_⟩
    constructor <;> linarith [h.1, h.2]
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, fun u hu h => h2 (-u) ((mem_xs_rotP hP hp).1 hu) ?_⟩
    constructor <;> linarith [h.1, h.2]

private theorem up_rotP {P : Finset Pt} {y y' : Pt} {s : ℝ} :
    Up (rotP P) s (rot y) (rot y') ↔ Up P (-s) y y' := by
  unfold Up
  rw [rot_mem_rotP, forall_rotP]
  simp only [ht_rot, neg_inj]
  rfl

/-- The upper corner at `v` closes a face whose rightmost vertex is the next vertex on the
highest-slope line through `v`. -/
private def RU (P : Finset Pt) (v : Pt) : Prop :=
  ∃ Y ∈ P, ∃ r x, ht r v.1 = v.2 ∧ (∀ z ∈ P, ht z v.1 = v.2 → r.1 ≤ z.1) ∧ x ∈ xs P r ∧
    Nxt P r v.1 x ∧ Up P x Y r ∧ ∀ u ∈ xs P Y, ¬ (v.1 ≤ u ∧ u < x)

/-- The lower corner at `v` closes a face whose rightmost vertex is the next vertex on the
lowest-slope line through `v`. -/
private def RD (P : Finset Pt) (v : Pt) : Prop :=
  ∃ r ∈ P, ∃ Y x, ht r v.1 = v.2 ∧ (∀ z ∈ P, ht z v.1 = v.2 → z.1 ≤ r.1) ∧ x ∈ xs P r ∧
    Nxt P r v.1 x ∧ Up P x r Y ∧ Nxt P Y v.1 x

private theorem ru_of_rotP {P : Finset Pt} (hP : Gen P) {v : Pt} (h : LD (rotP P) (-v)) :
    RU P v := by
  obtain ⟨y, hy, y', s, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨Y, rfl⟩ : ∃ Y, y = rot Y := ⟨rot y, (rot_rot y).symm⟩
  obtain ⟨r, rfl⟩ : ∃ r, y' = rot r := ⟨rot y', (rot_rot y').symm⟩
  have hY := rot_mem_rotP.1 hy
  have hr := rot_mem_rotP.1 h5.1
  rw [forall_rotP] at h2
  simp only [Prod.fst_neg, Prod.snd_neg, ht_rot, neg_neg, neg_inj] at h1 h2 h4 h6
  refine ⟨Y, hY, r, -s, h1, fun z hz h => h2 z hz h, (mem_xs_rotP hP hr).1 h3,
    by simpa using (nxt_rotP hP hr).1 h4, up_rotP.1 h5, fun u hu h => ?_⟩
  exact h6 (-u) ((mem_xs_rotP hP hY).2 (by simpa using hu)) ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem rd_of_rotP {P : Finset Pt} (hP : Gen P) {v : Pt} (h : LU (rotP P) (-v)) :
    RD P v := by
  obtain ⟨y, hy, y', s, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r, y = rot r := ⟨rot y, (rot_rot y).symm⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, y' = rot Y := ⟨rot y', (rot_rot y').symm⟩
  have hr := rot_mem_rotP.1 hy
  have hY := rot_mem_rotP.1 h5.1
  rw [forall_rotP] at h2
  simp only [Prod.fst_neg, Prod.snd_neg, ht_rot, neg_neg, neg_inj] at h1 h2 h4 h6
  exact ⟨r, hr, Y, -s, h1, fun z hz h => h2 z hz h, (mem_xs_rotP hP hr).1 h3,
    by simpa using (nxt_rotP hP hr).1 h4, up_rotP.1 h5, by simpa using (nxt_rotP hP hY).1 h6⟩

open Classical in
private theorem card_inc_le' {P : Finset Pt} (hP : Gen P) :
    (inc P).card ≤ (verts P).card + 2 * P.card + ((verts P).filter (RU P)).card +
      ((verts P).filter (RD P)).card := by
  have h := (card_inc_rotP hP).trans (card_inc_le hP.rotP)
  rw [card_verts_rotP hP, card_rotP] at h
  have h1 : ((verts (rotP P)).filter (LD (rotP P))).card ≤ ((verts P).filter (RU P)).card := by
    refine Finset.card_le_card_of_injOn (fun v => -v) (fun v hv => ?_)
      fun _ _ _ _ h => neg_injective h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(neg_mem_verts_rotP hP).1 (by simpa using h1),
      ru_of_rotP hP (by simpa using h2)⟩)
  have h2 : ((verts (rotP P)).filter (LU (rotP P))).card ≤ ((verts P).filter (RD P)).card := by
    refine Finset.card_le_card_of_injOn (fun v => -v) (fun v hv => ?_)
      fun _ _ _ _ h => neg_injective h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(neg_mem_verts_rotP hP).1 (by simpa using h1),
      rd_of_rotP hP (by simpa using h2)⟩)
  omega

/-- The face above `v` is a triangle with left vertex `(s, _)` and right vertex `(x, _)`. -/
private def TU (P : Finset Pt) (v : Pt) : Prop :=
  ∃ y ∈ P, ∃ r ∈ P, ∃ Y ∈ P, ∃ s x, ht y v.1 = v.2 ∧ ht r v.1 = v.2 ∧
    (∀ z ∈ P, ht z v.1 = v.2 → r.1 ≤ z.1 ∧ z.1 ≤ y.1) ∧ s ∈ xs P y ∧ x ∈ xs P r ∧
    Nxt P y s v.1 ∧ Nxt P r v.1 x ∧ Up P s y Y ∧ Up P x Y r ∧ Nxt P Y s x

/-- The face below `v` is a triangle with left vertex `(s, _)` and right vertex `(x, _)`. -/
private def TD (P : Finset Pt) (v : Pt) : Prop :=
  ∃ y ∈ P, ∃ r ∈ P, ∃ Y ∈ P, ∃ s x, ht y v.1 = v.2 ∧ ht r v.1 = v.2 ∧
    (∀ z ∈ P, ht z v.1 = v.2 → y.1 ≤ z.1 ∧ z.1 ≤ r.1) ∧ s ∈ xs P y ∧ x ∈ xs P r ∧
    Nxt P y s v.1 ∧ Nxt P r v.1 x ∧ Up P s Y y ∧ Up P x r Y ∧ Nxt P Y s x

private theorem tu_of {P : Finset Pt} (hP : Gen P) {v : Pt} (hL : LU P v) (hR : RU P v) :
    TU P v := by
  obtain ⟨y, hy, y', s, a1, a2, a3, a4, a5, a6⟩ := hL
  obtain ⟨Y, hY, r, x, b1, b2, b3, b4, b5, b6⟩ := hR
  have hy' := a5.1
  have hr := b5.1
  have hYt : ht r v.1 < ht Y v.1 := ht_lt_of_down b5.2.1 b5.2.2.1 b4.1
  have hy't : ht y v.1 < ht y' v.1 := ht_lt_of_up a5.2.1 a5.2.2.1 a4.1
  have hx : ¬ ht y' x < ht r x := fun h => by
    obtain ⟨u, h1, h2, -, h3⟩ := exists_cross hP hy' hr b4.1 (by rw [b1, ← a1]; exact hy't) h
    exact b4.2 u h3 ⟨h1, h2⟩
  have hsx : s < x := a4.1.trans b4.1
  have e : y' = Y := by
    rcases lt_trichotomy (ht Y s) (ht y s) with h | h | h
    · obtain ⟨u, h1, h2, h3, -⟩ := exists_cross hP hy hY a4.1 h (by rw [a1, ← b1]; exact hYt)
      exact absurd ⟨h1, h2⟩ (a4.2 u h3)
    · have h1 : Y.1 < y.1 := by
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.1 hc) with e | e
        · have : y = Y := hP (by exact_mod_cast hy) (by exact_mod_cast hY) e
          rw [← this, a1, b1] at hYt; exact lt_irrefl _ hYt
        · have := ht_lt_of_up h.symm e a4.1
          rw [a1, ← b1] at this; exact absurd this (not_lt.2 hYt.le)
      by_contra hne
      have h2 := a5.2.2.2 Y hY h h1
      have h3 : Y.1 < y'.1 := lt_of_le_of_ne h2 (hP.ne hY hy' (Ne.symm hne))
      exact hx (by rw [b5.2.1]; exact ht_lt_of_up (h.trans a5.2.1.symm) h3 hsx)
    · rw [← a5.2.1] at h
      rcases lt_trichotomy (ht y' x) (ht Y x) with h' | h' | h'
      · exact absurd (by rw [b5.2.1]; exact h') hx
      · by_contra hne
        have h1 : ¬ y'.1 < Y.1 := fun hc => by
          have h2 := b5.2.2.2 y' hy' h' hc
          rcases eq_or_lt_of_le h2 with e | e
          · have : y' = r := hP (by exact_mod_cast hy') (by exact_mod_cast hr) e
            rw [this, b1, a1] at hy't; exact lt_irrefl _ hy't
          · have := ht_lt_of_down (h'.trans b5.2.1.symm) e b4.1
            rw [b1, ← a1] at this; exact absurd this (not_lt.2 hy't.le)
        have h2 : Y.1 < y'.1 := lt_of_le_of_ne (not_lt.1 h1) (hP.ne hY hy' (Ne.symm hne))
        exact absurd (ht_lt_of_down h'.symm h2 hsx) (not_lt.2 h.le)
      · obtain ⟨u, h1, h2, h3, h4⟩ := exists_cross hP hY hy' hsx h h'
        rcases lt_or_ge u v.1 with h5 | h5
        · exact absurd ⟨h1, h5⟩ (a6.2 u h4)
        · exact absurd ⟨h5, h2⟩ (b6 u h3)
  subst e
  refine ⟨y, hy, r, hr, y', hY, s, x, a1, b1, fun z hz h => ⟨b2 z hz h, a2 z hz h⟩, a3, b3, a4, b4,
    a5, b5, hsx, fun u hu h => ?_⟩
  rcases lt_or_ge u v.1 with h5 | h5
  · exact a6.2 u hu ⟨h.1, h5⟩
  · exact b6 u hu ⟨h5, h.2⟩

private theorem td_of {P : Finset Pt} (hP : Gen P) {v : Pt} (hL : LD P v) (hR : RD P v) :
    TD P v := by
  have h1 : LU (rotP P) (-v) := by
    obtain ⟨r, hr, Y, x, h1, h2, h3, h4, h5, h6⟩ := hR
    refine ⟨rot r, rot_mem_rotP.2 hr, rot Y, -x, by simp [ht_rot, h1], ?_, ?_, ?_, ?_, ?_⟩
    · rw [forall_rotP]
      intro z hz h
      exact h2 z hz (by simpa [ht_rot] using h)
    · exact (mem_xs_rotP hP hr).2 (by simpa using h3)
    · exact (nxt_rotP hP hr).2 (by simpa using h4)
    · exact up_rotP.2 (by simpa using h5)
    · exact (nxt_rotP hP h5.1).2 (by simpa using h6)
  have h2 : RU (rotP P) (-v) := ru_of_rotP hP.rotP (by rw [rotP_rotP, neg_neg]; exact hL)
  obtain ⟨y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := tu_of hP.rotP h1 h2
  obtain ⟨y, rfl⟩ : ∃ Y, y = rot Y := ⟨rot y, (rot_rot y).symm⟩
  obtain ⟨r, rfl⟩ : ∃ Y, r = rot Y := ⟨rot r, (rot_rot r).symm⟩
  obtain ⟨Y, rfl⟩ : ∃ Z, Y = rot Z := ⟨rot Y, (rot_rot Y).symm⟩
  rw [rot_mem_rotP] at hy hr hY
  rw [forall_rotP] at a3
  simp only [Prod.fst_neg, Prod.snd_neg, ht_rot, neg_neg, neg_inj] at a1 a2 a3 a6 a7
  exact ⟨r, hr, y, hy, Y, hY, -x, -s, a2, a1, a3, (mem_xs_rotP hP hr).1 a5,
    (mem_xs_rotP hP hy).1 a4, by simpa using (nxt_rotP hP hr).1 a7,
    by simpa using (nxt_rotP hP hy).1 a6, up_rotP.1 a9, up_rotP.1 a8, (nxt_rotP hP hY).1 a10⟩

/-- No line of `P` separates the points `a`, `b` of the dual plane. -/
private def Miss (P : Finset Pt) (a b : Pt) : Prop :=
  ∀ z ∈ P, 0 ≤ (ht z a.1 - a.2) * (ht z b.1 - b.2)

private theorem Miss.symm {P : Finset Pt} {a b : Pt} (h : Miss P a b) : Miss P b a :=
  fun z hz => by rw [mul_comm]; exact h z hz

private theorem Nxt.miss {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {s t : ℝ}
    (h : Nxt P p s t) :
    Miss P (vt p s) (vt p t) := by
  intro z hz
  simp only [vt]
  by_contra hc
  rcases mul_neg_iff.1 (not_le.1 hc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, h3, h4, -, h5⟩ := exists_cross hP hz hp h.1 (sub_pos.1 h1) (sub_neg.1 h2)
    exact h.2 u h5 ⟨h3, h4⟩
  · obtain ⟨u, h3, h4, h5, -⟩ := exists_cross hP hp hz h.1 (sub_neg.1 h1) (sub_pos.1 h2)
    exact h.2 u h5 ⟨h3, h4⟩

/-- The segment `a b` of the line dual to `z` is a side of a triangular face with apex `x`. -/
private def App (P : Finset Pt) (z a b x : Pt) : Prop :=
  (∃ q ∈ P, q ≠ z ∧ ht q a.1 = a.2 ∧ ht q x.1 = x.2) ∧
  (∃ q ∈ P, q ≠ z ∧ ht q b.1 = b.2 ∧ ht q x.1 = x.2) ∧ Miss P a b ∧ Miss P a x ∧ Miss P b x

/-- The edge to the right of the vertex at `a` has a triangle above it. -/
private def UT (P : Finset Pt) (z : Pt) (a : ℝ) : Prop :=
  ∃ b ∈ xs P z, Nxt P z a b ∧ ∃ x : Pt, ht z x.1 < x.2 ∧ App P z (vt z a) (vt z b) x

/-- The edge to the right of the vertex at `a` has a triangle below it. -/
private def DT (P : Finset Pt) (z : Pt) (a : ℝ) : Prop :=
  ∃ b ∈ xs P z, Nxt P z a b ∧ ∃ x : Pt, x.2 < ht z x.1 ∧ App P z (vt z a) (vt z b) x

private theorem Up.mem_xs {P : Finset Pt} (hP : Gen P) {s : ℝ} {y y' : Pt} (hy : y ∈ P)
    (h : Up P s y y') : s ∈ xs P y ∧ s ∈ xs P y' := by
  have hne : y ≠ y' := fun e => by have := h.2.2.1; simp [e] at this
  exact ⟨(OrdinaryLines.mem_xs hP hy).2 ⟨y', h.1, hne.symm, h.2.1⟩,
    (OrdinaryLines.mem_xs hP h.1).2 ⟨y, hy, hne, h.2.1.symm⟩⟩

private theorem Up.right_unique {P : Finset Pt} (hP : Gen P) {s : ℝ} {y y₁ y₂ : Pt}
    (u₁ : Up P s y y₁)
    (u₂ : Up P s y y₂) : y₁ = y₂ :=
  hP (by exact_mod_cast u₁.1) (by exact_mod_cast u₂.1)
    (le_antisymm (u₂.2.2.2 y₁ u₁.1 u₁.2.1 u₁.2.2.1) (u₁.2.2.2 y₂ u₂.1 u₂.2.1 u₂.2.2.1))

/-!
## Counting the edges of a line arrangement that border two triangles
-/

private theorem app_of_triangle {P : Finset Pt} (hP : Gen P) {v y r Y : Pt} {s x : ℝ} (hy : y ∈ P)
    (hr : r ∈ P) (hY : Y ∈ P) (h1 : ht y v.1 = v.2) (h2 : ht r v.1 = v.2)
    (h3 : ht Y s = ht y s) (h4 : ht Y x = ht r x) (n1 : y ≠ Y) (n2 : r ≠ Y) (n3 : y ≠ r)
    (e1 : Nxt P y s v.1) (e2 : Nxt P r v.1 x) (e3 : Nxt P Y s x) :
    App P y (vt y s) (vt y v.1) (vt r x) ∧ App P r (vt r v.1) (vt r x) (vt y s) ∧
      App P Y (vt Y s) (vt Y x) v := by
  have m1 := e1.miss hP hy
  have m2 := e2.miss hP hr
  have m3 := e3.miss hP hY
  have v1 : vt y v.1 = v := by ext <;> simp [vt, h1]
  have v2 : vt r v.1 = v := by ext <;> simp [vt, h2]
  have v3 : vt Y s = vt y s := by simp [vt, h3]
  have v4 : vt Y x = vt r x := by simp [vt, h4]
  rw [v1] at m1 ⊢
  rw [v2] at m2 ⊢
  rw [v3, v4] at m3 ⊢
  exact ⟨⟨⟨Y, hY, n1.symm, h3, h4⟩, ⟨r, hr, n3.symm, h2, rfl⟩, m1, m3, m2⟩,
    ⟨⟨y, hy, n3, h1, rfl⟩, ⟨Y, hY, n2.symm, h4, h3⟩, m2, m1.symm, m3.symm⟩,
    ⟨⟨y, hy, n1, rfl, h1⟩, ⟨r, hr, n2, rfl, h2⟩, m3, m1, m2.symm⟩⟩

open Classical in
private theorem card_ut {P : Finset Pt} (hP : Gen P) :
    2 * ((verts P).filter (TU P)).card + ((verts P).filter (TD P)).card ≤
      ((inc P).filter fun i => UT P i.1 i.2).card := by
  have key : (((verts P).filter (TU P)).disjSum
      (((verts P).filter (TU P)).disjSum ((verts P).filter (TD P)))).card ≤
      ((inc P).filter fun i => UT P i.1 i.2).card := by
    refine card_le_of_rel (fun w i => Sum.elim
      (fun v => ht i.1 v.1 = v.2 ∧ Nxt P i.1 i.2 v.1 ∧ v.1 ∈ xs P i.1 ∧
        (∀ z ∈ P, ht z v.1 = v.2 → z.1 ≤ i.1.1) ∧ ∃ Y, Up P i.2 i.1 Y)
      (Sum.elim
        (fun v => vt i.1 i.2 = v ∧ ∀ z ∈ P, ht z v.1 = v.2 → i.1.1 ≤ z.1)
        (fun v => ∃ y, ∃ r ∈ P, ∃ x, Up P i.2 i.1 y ∧ ht y v.1 = v.2 ∧ Nxt P y i.2 v.1 ∧
          v.1 ∈ xs P y ∧ Nxt P i.1 i.2 x ∧ x ∈ xs P i.1 ∧ Up P x r i.1)) w) ?_ ?_
    · intro w hw
      rw [Finset.mem_disjSum] at hw
      rcases hw with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨hv, y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
          Finset.mem_filter.1 hv
        have l1 := a8.2.2.1
        have l2 := a9.2.2.1
        have := app_of_triangle hP hy hr hY a1 a2 a8.2.1 a9.2.1.symm (fun e => by simp [e] at l1)
          (fun e => by simp [e] at l2) (fun e => by simp [e] at l1; linarith) a6 a7 a10
        have hvy := mem_xs_of_verts hP hy hv a1
        exact ⟨⟨y, s⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hy, a4⟩, v.1, hvy, a6, vt r x,
          ht_lt_of_up (a2.trans a1.symm) (l2.trans l1) a7.1, this.1⟩, a1, a6, hvy,
          fun z hz h => (a3 z hz h).2, Y, a8⟩
      · rw [Finset.mem_disjSum] at hw
        rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · obtain ⟨hv, y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
            Finset.mem_filter.1 hv
          have l1 := a8.2.2.1
          have l2 := a9.2.2.1
          have := app_of_triangle hP hy hr hY a1 a2 a8.2.1 a9.2.1.symm (fun e => by simp [e] at l1)
            (fun e => by simp [e] at l2) (fun e => by simp [e] at l1; linarith) a6 a7 a10
          have hvr := mem_xs_of_verts hP hr hv a2
          exact ⟨⟨r, v.1⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hr, hvr⟩, x, a5, a7, vt y s,
            ht_lt_of_down (a2.trans a1.symm) (l2.trans l1) a6.1, this.2.1⟩,
            by ext <;> simp [vt, a2], fun z hz h => (a3 z hz h).1⟩
        · obtain ⟨hv, y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
            Finset.mem_filter.1 hv
          have l1 := a8.2.2.1
          have l2 := a9.2.2.1
          have := app_of_triangle hP hy hr hY a1 a2 a8.2.1.symm a9.2.1 (fun e => by simp [e] at l1)
            (fun e => by simp [e] at l2) (fun e => by simp [e] at l1; linarith) a6 a7 a10
          have hvy := mem_xs_of_verts hP hy hv a1
          have hYx := (a9.mem_xs hP hr).2
          refine ⟨⟨Y, s⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hY, (a8.mem_xs hP hY).1⟩, x, hYx, a10, v,
            ?_, this.2.2⟩, y, r, hr, x, a8, a1, a6, hvy, a10, hYx, a9⟩
          have := ht_lt_of_up a8.2.1 l1 a6.1
          rwa [a1] at this
    · intro w hw w' hw' ⟨z, a⟩ h h'
      rcases w with v | v | v <;> rcases w' with v' | v' | v' <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h h'
      · have e := Nxt.right_unique h.2.2.1 h'.2.2.1 h.2.1 h'.2.1
        have : v = v' := Prod.ext e (by rw [← h.1, ← h'.1, e])
        rw [this]
      · obtain ⟨-, -, -, -, Y, hY⟩ := h
        exact absurd (h'.2 Y hY.1 (by rw [← h'.1]; exact hY.2.1)) (not_le.2 hY.2.2.1)
      · obtain ⟨y, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h'
        have e := Nxt.right_unique h.2.2.1 h6 h.2.1 h5
        exact absurd (h.2.2.2.1 r hr (by rw [e, ← h7.2.1, ← e, h.1])) (not_le.2 h7.2.2.1)
      · obtain ⟨-, -, -, -, Y, hY⟩ := h'
        exact absurd (h.2 Y hY.1 (by rw [← h.1]; exact hY.2.1)) (not_le.2 hY.2.2.1)
      · rw [← h.1, ← h'.1]
      · obtain ⟨y, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h'
        exact absurd (h.2 y h1.1 (by rw [← h.1]; exact h1.2.1)) (not_le.2 h1.2.2.1)
      · obtain ⟨y, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
        have e := Nxt.right_unique h'.2.2.1 h6 h'.2.1 h5
        exact absurd (h'.2.2.2.1 r hr (by rw [e, ← h7.2.1, ← e, h'.1])) (not_le.2 h7.2.2.1)
      · obtain ⟨y, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
        exact absurd (h'.2 y h1.1 (by rw [← h'.1]; exact h1.2.1)) (not_le.2 h1.2.2.1)
      · obtain ⟨y, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
        obtain ⟨y', r', hr', x', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
        have := Up.right_unique hP h1 h1'
        subst this
        have e := Nxt.right_unique h4 h4' h3 h3'
        have : v = v' := Prod.ext e (by rw [← h2, ← h2', e])
        rw [this]
  rw [Finset.card_disjSum, Finset.card_disjSum] at key
  omega

open Classical in
private theorem card_dt {P : Finset Pt} (hP : Gen P) :
    2 * ((verts P).filter (TD P)).card + ((verts P).filter (TU P)).card ≤
      ((inc P).filter fun i => DT P i.1 i.2).card := by
  have key : (((verts P).filter (TD P)).disjSum
      (((verts P).filter (TD P)).disjSum ((verts P).filter (TU P)))).card ≤
      ((inc P).filter fun i => DT P i.1 i.2).card := by
    refine card_le_of_rel (fun w i => Sum.elim
      (fun v => ht i.1 v.1 = v.2 ∧ Nxt P i.1 i.2 v.1 ∧ v.1 ∈ xs P i.1 ∧
        (∀ z ∈ P, ht z v.1 = v.2 → i.1.1 ≤ z.1) ∧ ∃ Y ∈ P, Up P i.2 Y i.1)
      (Sum.elim
        (fun v => vt i.1 i.2 = v ∧ ∀ z ∈ P, ht z v.1 = v.2 → z.1 ≤ i.1.1)
        (fun v => ∃ y ∈ P, ∃ r ∈ P, ∃ x, Up P i.2 y i.1 ∧ ht y v.1 = v.2 ∧ Nxt P y i.2 v.1 ∧
          v.1 ∈ xs P y ∧ Nxt P i.1 i.2 x ∧ x ∈ xs P i.1 ∧ Up P x i.1 r)) w) ?_ ?_
    · intro w hw
      rw [Finset.mem_disjSum] at hw
      rcases hw with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨hv, y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
          Finset.mem_filter.1 hv
        have l1 := a8.2.2.1
        have l2 := a9.2.2.1
        have := app_of_triangle hP hy hr hY a1 a2 a8.2.1.symm a9.2.1 (fun e => by simp [e] at l1)
          (fun e => by simp [e] at l2) (fun e => by simp [e] at l1; linarith) a6 a7 a10
        have hvy := mem_xs_of_verts hP hy hv a1
        exact ⟨⟨y, s⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hy, a4⟩, v.1, hvy, a6, vt r x,
          ht_lt_of_up (a1.trans a2.symm) (l1.trans l2) a7.1, this.1⟩, a1, a6, hvy,
          fun z hz h => (a3 z hz h).1, Y, hY, a8⟩
      · rw [Finset.mem_disjSum] at hw
        rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · obtain ⟨hv, y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
            Finset.mem_filter.1 hv
          have l1 := a8.2.2.1
          have l2 := a9.2.2.1
          have := app_of_triangle hP hy hr hY a1 a2 a8.2.1.symm a9.2.1 (fun e => by simp [e] at l1)
            (fun e => by simp [e] at l2) (fun e => by simp [e] at l1; linarith) a6 a7 a10
          have hvr := mem_xs_of_verts hP hr hv a2
          exact ⟨⟨r, v.1⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hr, hvr⟩, x, a5, a7, vt y s,
            ht_lt_of_down (a1.trans a2.symm) (l1.trans l2) a6.1, this.2.1⟩,
            by ext <;> simp [vt, a2], fun z hz h => (a3 z hz h).2⟩
        · obtain ⟨hv, y, hy, r, hr, Y, hY, s, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
            Finset.mem_filter.1 hv
          have l1 := a8.2.2.1
          have l2 := a9.2.2.1
          have := app_of_triangle hP hy hr hY a1 a2 a8.2.1 a9.2.1.symm (fun e => by simp [e] at l1)
            (fun e => by simp [e] at l2) (fun e => by simp [e] at l1; linarith) a6 a7 a10
          have hvy := mem_xs_of_verts hP hy hv a1
          have hYx := (a9.mem_xs hP hY).1
          refine ⟨⟨Y, s⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hY, (a8.mem_xs hP hy).2⟩, x, hYx, a10, v,
            ?_, this.2.2⟩, y, hy, r, hr, x, a8, a1, a6, hvy, a10, hYx, a9⟩
          have := ht_lt_of_up a8.2.1 l1 a6.1
          rwa [a1] at this
    · intro w hw w' hw' ⟨z, a⟩ h h'
      rcases w with v | v | v <;> rcases w' with v' | v' | v' <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h h'
      · have e := Nxt.right_unique h.2.2.1 h'.2.2.1 h.2.1 h'.2.1
        have : v = v' := Prod.ext e (by rw [← h.1, ← h'.1, e])
        rw [this]
      · obtain ⟨-, -, -, -, Y, hY, hY'⟩ := h
        exact absurd (h'.2 Y hY (by rw [← h'.1]; exact hY'.2.1.symm)) (not_le.2 hY'.2.2.1)
      · obtain ⟨y, hy, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h'
        have e := Nxt.right_unique h.2.2.1 h6 h.2.1 h5
        exact absurd (h.2.2.2.1 r hr (by rw [e, h7.2.1, ← e, h.1])) (not_le.2 h7.2.2.1)
      · obtain ⟨-, -, -, -, Y, hY, hY'⟩ := h'
        exact absurd (h.2 Y hY (by rw [← h.1]; exact hY'.2.1.symm)) (not_le.2 hY'.2.2.1)
      · rw [← h.1, ← h'.1]
      · obtain ⟨y, hy, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h'
        exact absurd (h.2 y hy (by rw [← h.1]; exact h1.2.1.symm)) (not_le.2 h1.2.2.1)
      · obtain ⟨y, hy, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
        have e := Nxt.right_unique h'.2.2.1 h6 h'.2.1 h5
        exact absurd (h'.2.2.2.1 r hr (by rw [e, h7.2.1, ← e, h'.1])) (not_le.2 h7.2.2.1)
      · obtain ⟨y, hy, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
        exact absurd (h'.2 y hy (by rw [← h'.1]; exact h1.2.1.symm)) (not_le.2 h1.2.2.1)
      · obtain ⟨y, hy, r, hr, x, h1, h2, h3, h4, h5, h6, h7⟩ := h
        obtain ⟨y', hy', r', hr', x', h1', h2', h3', h4', h5', h6', h7'⟩ := h'
        have := Up.injective hP hy hy' h1 h1'
        subst this
        have e := Nxt.right_unique h4 h4' h3 h3'
        have : v = v' := Prod.ext e (by rw [← h2, ← h2', e])
        rw [this]
  rw [Finset.card_disjSum, Finset.card_disjSum] at key
  omega

open Classical in
/-- The incidences whose edge to the right does not border triangles on both sides, and the
incidences at vertices of large degree, are controlled by the number of double vertices. -/
private theorem card_bad_sides {P : Finset Pt} (hP : Gen P) :
    ((inc P).filter fun i => ¬ UT P i.1 i.2).card + ((inc P).filter fun i => ¬ DT P i.1 i.2).card +
      4 * (inc P).card ≤ 12 * (verts P).card + 12 * P.card := by
  have h1 := card_inc_le hP
  have h2 := card_inc_le' hP
  have h3 : ((verts P).filter (LU P)).card + ((verts P).filter (RU P)).card ≤
      (verts P).card + ((verts P).filter (TU P)).card := by
    rw [← Finset.card_union_add_card_inter]
    refine add_le_add (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))) (Finset.card_le_card fun v hv => ?_)
    simp only [Finset.mem_inter, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1.1, tu_of hP hv.1.2 hv.2.2⟩
  have h4 : ((verts P).filter (LD P)).card + ((verts P).filter (RD P)).card ≤
      (verts P).card + ((verts P).filter (TD P)).card := by
    rw [← Finset.card_union_add_card_inter]
    refine add_le_add (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))) (Finset.card_le_card fun v hv => ?_)
    simp only [Finset.mem_inter, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1.1, td_of hP hv.1.2 hv.2.2⟩
  have h5 := card_ut hP
  have h6 := card_dt hP
  have h7 := Finset.card_filter_add_card_filter_not (s := inc P) (fun i => UT P i.1 i.2)
  have h8 := Finset.card_filter_add_card_filter_not (s := inc P) (fun i => DT P i.1 i.2)
  omega

open Classical in
private theorem card_bad_sides' {P : Finset Pt} (hP : Gen P) (h2 : (ordl P).card ≤ P.card) :
    ((inc P).filter fun i => ¬ UT P i.1 i.2).card + ((inc P).filter fun i => ¬ DT P i.1 i.2).card +
      ∑ v ∈ (verts P).filter (fun v => 4 ≤ (ptsOn P v).card), (ptsOn P v).card ≤ 16 * P.card := by
  have h := card_bad_sides hP
  rw [card_inc hP] at h
  have h1 : 12 * (verts P).card +
      ∑ v ∈ (verts P).filter (fun v => 4 ≤ (ptsOn P v).card), (ptsOn P v).card ≤
      4 * ∑ v ∈ verts P, (ptsOn P v).card + 4 * (ordl P).card := by
    rw [ordl, Finset.card_filter, Finset.sum_filter, Finset.card_eq_sum_ones, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have := two_le_card_ptsOn hP hv
    split_ifs <;> omega
  omega

/-!
## Edges of a line arrangement in a triangulated neighbourhood
-/

/-- The segment `u w` of the line dual to `z` is an edge between two triple points that borders a
triangle on each side. -/
private def Good (P : Finset Pt) (z u w : Pt) : Prop :=
  z ∈ P ∧ u ≠ w ∧ ht z u.1 = u.2 ∧ ht z w.1 = w.2 ∧ (ptsOn P u).card = 3 ∧ (ptsOn P w).card = 3 ∧
    (∃ x : Pt, ht z x.1 < x.2 ∧ App P z u w x) ∧ ∃ x : Pt, x.2 < ht z x.1 ∧ App P z u w x

/-- The segment `u x` of the line dual to `q` is an edge of the arrangement. -/
private def Edge (P : Finset Pt) (q u x : Pt) : Prop :=
  q ∈ P ∧ u ∈ verts P ∧ x ∈ verts P ∧ u ≠ x ∧ ht q u.1 = u.2 ∧ ht q x.1 = x.2 ∧ Miss P u x

/-- The edge `u w` and all the edges at its end points have the property `G`. -/
private def Star (P : Finset Pt) (G : Pt → Pt → Pt → Prop) (z u w : Pt) : Prop :=
  G z u w ∧ (∀ q x, Edge P q u x → G q u x) ∧ ∀ q x, Edge P q w x → G q w x

open Classical in
/-- The incidences whose edge to the right does not have the property `G`. -/
private noncomputable def bad (P : Finset Pt) (G : Pt → Pt → Pt → Prop) : Finset (Σ _ : Pt, ℝ) :=
  (inc P).filter fun i => ¬ ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ G i.1 (vt i.1 i.2) (vt i.1 b)

private theorem App.symm {P : Finset Pt} {z a b x : Pt} (h : App P z a b x) : App P z b a x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

private theorem Good.symm {P : Finset Pt} {z u w : Pt} (h : Good P z u w) : Good P z w u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨x, h7, h8⟩, ⟨y, h9, h10⟩⟩ := h
  exact ⟨h1, h2.symm, h4, h3, h6, h5, ⟨x, h7, h8.symm⟩, ⟨y, h9, h10.symm⟩⟩

private theorem Star.symm {P : Finset Pt} {G : Pt → Pt → Pt → Prop}
    (hG : ∀ z u w, G z u w → G z w u)
    {z u w : Pt} (h : Star P G z u w) : Star P G z w u :=
  ⟨hG _ _ _ h.1, h.2.2, h.2.1⟩

private theorem Miss.nxt {P : Finset Pt} (hP : Gen P) {q u x : Pt} (hq : q ∈ P)
    (h1 : ht q u.1 = u.2) (h2 : ht q x.1 = x.2) (hux : u.1 < x.1) (h : Miss P u x) :
    Nxt P q u.1 x.1 := by
  refine ⟨hux, fun c hc hc' => ?_⟩
  obtain ⟨z, hz, hzq, e⟩ := (mem_xs hP hq).1 hc
  have hne := hP.ne hz hq hzq
  have e1 := ht_sub z q c u.1
  have e2 := ht_sub z q c x.1
  have := h z hz
  rw [← h1, ← h2, e1, e2, e, sub_self] at this
  have h3 : 0 < (z.1 - q.1) ^ 2 := by positivity
  nlinarith [mul_pos h3 (mul_pos (sub_pos.2 hc'.1) (sub_pos.2 hc'.2))]

open Classical in
private theorem card_inc_filter {P : Finset Pt} (W : Finset Pt) :
    ((inc P).filter fun i => vt i.1 i.2 ∈ W).card ≤ ∑ v ∈ W, (ptsOn P v).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => vt i.1 i.2) (t := W)]
  · refine Finset.sum_le_sum fun v hv => ?_
    refine Finset.card_le_card_of_injOn (fun i => i.1) ?_ ?_
    · rintro ⟨p, s⟩ hi
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, mem_inc] at hi
      obtain ⟨⟨⟨hp, hs⟩, -⟩, rfl⟩ := hi
      exact Finset.mem_coe.2 (mem_ptsOn.2 ⟨hp, rfl⟩)
    · rintro ⟨p, s⟩ hi ⟨q, t⟩ hj h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hi hj
      have h1 := congrArg Prod.fst (hi.2.trans hj.2.symm)
      simp only [vt] at h1 h
      subst h h1
      rfl
  · intro i hi
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2

open Classical in
private theorem card_inc_filter' {P : Finset Pt} (W : Finset Pt) :
    ((inc P).filter fun i => ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ vt i.1 b ∈ W).card ≤
      ∑ v ∈ W, (ptsOn P v).card := by
  refine le_trans ?_ (card_inc_filter W)
  refine card_le_of_rel (fun i j => i.1 = j.1 ∧ Nxt P i.1 i.2 j.2 ∧ j.2 ∈ xs P j.1) ?_ ?_
  · rintro ⟨p, s⟩ hi
    obtain ⟨hi, b, hb, h1, h2⟩ := Finset.mem_filter.1 hi
    exact ⟨⟨p, b⟩, Finset.mem_filter.2 ⟨mem_inc.2 ⟨(mem_inc.1 hi).1, hb⟩, h2⟩, rfl, h1, hb⟩
  · rintro ⟨p, s⟩ hi ⟨q, t⟩ hj ⟨r, b⟩ h1 h2
    have hs := (mem_inc.1 (Finset.mem_filter.1 hi).1).2
    have ht := (mem_inc.1 (Finset.mem_filter.1 hj).1).2
    obtain ⟨rfl, h1, -⟩ := h1
    obtain ⟨rfl, h2, -⟩ := h2
    have := Nxt.left_unique hs ht h1 h2
    simp only at this
    subst this; rfl

open Classical in
private theorem card_bad_star {P : Finset Pt} (hP : Gen P) {G : Pt → Pt → Pt → Prop}
    (hG : ∀ z u w, G z u w → G z w u)
    (hG3 : ∀ z u w, G z u w → (ptsOn P u).card = 3 ∧ (ptsOn P w).card = 3) :
    (bad P (Star P G)).card ≤ 13 * (bad P G).card := by
  set W := (verts P).filter fun u => (ptsOn P u).card = 3 ∧ ∃ q x, Edge P q u x ∧ ¬ G q u x with hW
  have hWc : W.card ≤ 2 * (bad P G).card := by
    have : W.card ≤ (bad P G ×ˢ (Finset.univ : Finset Bool)).card := by
      refine card_le_of_rel (fun u j => cond j.2 (vt j.1.1 j.1.2 = u)
        (∃ b ∈ xs P j.1.1, Nxt P j.1.1 j.1.2 b ∧ vt j.1.1 b = u)) ?_ ?_
      · intro u hu
        obtain ⟨hu, -, q, x, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := Finset.mem_filter.1 hu
        have eu : vt q u.1 = u := Prod.ext rfl h5
        have ex : vt q x.1 = x := Prod.ext rfl h6
        have hu' := mem_xs_of_verts hP h1 h2 h5
        have hx' := mem_xs_of_verts hP h1 h3 h6
        rcases lt_trichotomy u.1 x.1 with e | e | e
        · refine ⟨(⟨q, u.1⟩, true), ?_, eu⟩
          have hn := h7.nxt hP h1 h5 h6 e
          simp only [Finset.mem_product, Finset.mem_univ, and_true, bad, Finset.mem_filter, mem_inc]
          refine ⟨⟨h1, hu'⟩, ?_⟩
          rintro ⟨b, hb, hb1, hb2⟩
          have := Nxt.right_unique hb hx' hb1 hn
          rw [this, eu, ex] at hb2
          exact h8 hb2
        · exact absurd (Prod.ext e (by rw [← h5, ← h6, e])) h4
        · have hn := h7.symm.nxt hP h1 h6 h5 e
          refine ⟨(⟨q, x.1⟩, false), ?_, u.1, hu', hn, eu⟩
          simp only [Finset.mem_product, Finset.mem_univ, and_true, bad, Finset.mem_filter, mem_inc]
          refine ⟨⟨h1, hx'⟩, ?_⟩
          rintro ⟨b, hb, hb1, hb2⟩
          have := Nxt.right_unique hb hu' hb1 hn
          rw [this, eu, ex] at hb2
          exact h8 (hG _ _ _ hb2)
      · rintro u - u' - ⟨i, b⟩ h h'
        cases b
        · obtain ⟨b, hb, h1, rfl⟩ := h
          obtain ⟨b', hb', h1', rfl⟩ := h'
          rw [Nxt.right_unique hb hb' h1 h1']
        · exact h.symm.trans h'
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
    omega
  have hWs : ∑ v ∈ W, (ptsOn P v).card = 3 * W.card := by
    rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2.1, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hsub : bad P (Star P G) ⊆ bad P G ∪ (((inc P).filter fun i => vt i.1 i.2 ∈ W) ∪
      (inc P).filter fun i => ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ vt i.1 b ∈ W) := by
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.1 hi
    have hi' := mem_inc.1 hi
    by_cases hb : i ∈ bad P G
    · exact Finset.mem_union_left _ hb
    · have hb' : ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ G i.1 (vt i.1 i.2) (vt i.1 b) := by
        by_contra hc
        exact hb (Finset.mem_filter.2 ⟨hi, hc⟩)
      obtain ⟨b, hb1, hb2, hb3⟩ := hb'
      obtain ⟨d1, d2⟩ := hG3 _ _ _ hb3
      refine Finset.mem_union_right _ ?_
      by_cases hu : vt i.1 i.2 ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, hu⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, b, hb1, hb2, ?_⟩)
        by_contra hw
        refine h ⟨b, hb1, hb2, hb3, fun q x he => ?_, fun q x he => ?_⟩
        · by_contra hc
          exact hu (Finset.mem_filter.2 ⟨vt_mem_verts hP hi'.1 hi'.2, d1, q, x, he, hc⟩)
        · by_contra hc
          exact hw (Finset.mem_filter.2 ⟨vt_mem_verts hP hi'.1 hb1, d2, q, x, he, hc⟩)
  have h1 := card_inc_filter (P := P) W
  have h2 := card_inc_filter' (P := P) W
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := Finset.card_union_le ((inc P).filter fun i => vt i.1 i.2 ∈ W)
    ((inc P).filter fun i => ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ vt i.1 b ∈ W)
  omega

open Classical in
private theorem card_bad_good {P : Finset Pt} (hP : Gen P) (h2 : (ordl P).card ≤ P.card) :
    (bad P (Good P)).card ≤ 36 * P.card := by
  set W := (verts P).filter fun u => (ptsOn P u).card ≠ 3
  have hWs : ∑ v ∈ W, (ptsOn P v).card ≤ 2 * (ordl P).card +
      ∑ v ∈ (verts P).filter (fun v => 4 ≤ (ptsOn P v).card), (ptsOn P v).card := by
    rw [ordl, Finset.card_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have := two_le_card_ptsOn hP hv
    split_ifs <;> omega
  have hsub : bad P (Good P) ⊆ (((inc P).filter fun i => ¬ UT P i.1 i.2) ∪
      ((inc P).filter fun i => ¬ DT P i.1 i.2)) ∪ (((inc P).filter fun i => vt i.1 i.2 ∈ W) ∪
      (inc P).filter fun i => ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ vt i.1 b ∈ W) := by
    intro i hi
    obtain ⟨hi, h⟩ := Finset.mem_filter.1 hi
    have hi' := mem_inc.1 hi
    simp only [Finset.mem_union, Finset.mem_filter, hi, true_and]
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨b, hb, hn, x, hx1, hx2⟩, b', hb', hn', x', hx1', hx2'⟩, h1, h3⟩ := hc
    have := Nxt.right_unique hb hb' hn hn'
    subst this
    have d1 : (ptsOn P (vt i.1 i.2)).card = 3 := by
      by_contra hc
      exact h1 (Finset.mem_filter.2 ⟨vt_mem_verts hP hi'.1 hi'.2, hc⟩)
    have d2 : (ptsOn P (vt i.1 b)).card = 3 := by
      by_contra hc
      exact h3 b hb hn (Finset.mem_filter.2 ⟨vt_mem_verts hP hi'.1 hb, hc⟩)
    refine h ⟨b, hb, hn, hi'.1, fun e => ?_, rfl, rfl, d1, d2, ⟨x, hx1, hx2⟩, ⟨x', hx1', hx2'⟩⟩
    exact hn.1.ne (congrArg Prod.fst e)
  have h1 := card_inc_filter (P := P) W
  have h2 := card_inc_filter' (P := P) W
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := Finset.card_union_le ((inc P).filter fun i => vt i.1 i.2 ∈ W)
    ((inc P).filter fun i => ∃ b ∈ xs P i.1, Nxt P i.1 i.2 b ∧ vt i.1 b ∈ W)
  have h5 := Finset.card_union_le ((inc P).filter fun i => ¬ UT P i.1 i.2)
    ((inc P).filter fun i => ¬ DT P i.1 i.2)
  have h6 := card_bad_sides' hP ‹_›
  omega

/-- The edge and its neighbourhood of radius two consist of good edges. -/
private def Good2 (P : Finset Pt) : Pt → Pt → Pt → Prop := Star P (Star P (Good P))

private theorem card_bad_good2 {P : Finset Pt} (hP : Gen P) (h2 : (ordl P).card ≤ P.card) :
    (bad P (Good2 P)).card ≤ 6084 * P.card := by
  have h := card_bad_good hP h2
  have h3 : ∀ z u w, Good P z u w → (ptsOn P u).card = 3 ∧ (ptsOn P w).card = 3 :=
    fun z u w h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have h1 := card_bad_star hP (G := Good P) (fun _ _ _ h => h.symm) h3
  have h2 := card_bad_star hP (G := Star P (Good P))
    (fun _ _ _ h => h.symm fun _ _ _ h => h.symm) fun z u w h => h3 z u w h.1
  unfold Good2
  omega

/-!
## Rows of triangles along a line of an arrangement
-/

/-- The signed height of the line dual to `z` above the point `u` of the dual plane. -/
private def ev (z u : Pt) : ℝ := ht z u.1 - u.2

private theorem sq_mul_aux (a b c : ℝ) : a * b * (a * c) = a ^ 2 * (b * c) := by ring

private theorem nonneg_of_sq {a b c : ℝ} (ha : a ≠ 0) (h : 0 ≤ a * b * (a * c)) : 0 ≤ b * c :=
  nonneg_of_mul_nonneg_right (sq_mul_aux a b c ▸ h) (by positivity)

private theorem pos_of_sq {a b c : ℝ} (h : 0 < a * b * (a * c)) : 0 < b * c :=
  pos_of_mul_pos_right (sq_mul_aux a b c ▸ h) (sq_nonneg a)

private theorem neg_of_sq {a b c : ℝ} (h : a * b * (a * c) < 0) : b * c < 0 := by
  rw [sq_mul_aux] at h
  exact (pos_iff_neg_of_mul_neg h).1 (lt_of_le_of_ne (sq_nonneg a) fun e => by simp [← e] at h)

private theorem ev_eq_zero {z u : Pt} : ev z u = 0 ↔ ht z u.1 = u.2 := sub_eq_zero

private theorem ev_eq {y q O x : Pt} (h1 : ht y O.1 = O.2) (h2 : ht q O.1 = O.2)
    (h3 : ht q x.1 = x.2) :
    ev y x = (q.1 - y.1) * (x.1 - O.1) := by
  unfold ev; unfold ht at *; linear_combination h1 - h2 + h3

private theorem eq_of_two {P : Finset Pt} (hP : Gen P) {p q u w : Pt} (hp : p ∈ P) (hq : q ∈ P)
    (huw : u.1 ≠ w.1) (h1 : ht p u.1 = u.2) (h2 : ht p w.1 = w.2) (h3 : ht q u.1 = u.2)
    (h4 : ht q w.1 = w.2) : p = q := by
  have h := ev_eq h3 h1 h2
  rw [ev_eq_zero.2 h4] at h
  have := (mul_eq_zero.1 h.symm).resolve_right (sub_ne_zero.2 huw.symm)
  exact hP (by exact_mod_cast hp) (by exact_mod_cast hq) (sub_eq_zero.1 this)

private theorem exists_third {P : Finset Pt} {O a b : Pt} (hO : (ptsOn P O).card = 3)
    (ha : a ∈ ptsOn P O)
    (hb : b ∈ ptsOn P O) (hab : a ≠ b) :
    ∃ y ∈ ptsOn P O, y ≠ a ∧ y ≠ b ∧ ∀ z ∈ ptsOn P O, z = a ∨ z = b ∨ z = y := by
  classical
  have h : (((ptsOn P O).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hO]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
  have hy' : y ∈ ((ptsOn P O).erase a).erase b := by simp [hy]
  simp only [Finset.mem_erase] at hy'
  refine ⟨y, hy'.2.2, hy'.2.1, hy'.1, fun z hz => ?_⟩
  by_contra hc
  push Not at hc
  have : z ∈ ((ptsOn P O).erase a).erase b := by simp [hz, hc.1, hc.2.1]
  rw [hy, Finset.mem_singleton] at this
  exact hc.2.2 this

private theorem lines_of {P : Finset Pt} {O a b c : Pt} (hO : (ptsOn P O).card = 3)
    (ha : a ∈ ptsOn P O)
    (hb : b ∈ ptsOn P O) (hc : c ∈ ptsOn P O) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ∀ z ∈ P, ht z O.1 = O.2 → z = c ∨ z = a ∨ z = b := by
  obtain ⟨y, -, -, -, h⟩ := exists_third hO ha hb hab
  have : c = y := ((h c hc).resolve_left hca).resolve_left hcb
  subst this
  intro z hz hz'
  rcases h z (mem_ptsOn.2 ⟨hz, hz'⟩) with e | e | e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · exact Or.inl e

/-- Two triangles with a corner at `O` on the lines `p`, `r` cannot occupy adjacent sectors if a
third line passes through `O`. -/
private theorem corner {O p r y a a' b b' : Pt} (hpy : p.1 ≠ y.1) (hry : r.1 ≠ y.1)
    (hp : ht p O.1 = O.2) (hr : ht r O.1 = O.2) (hy : ht y O.1 = O.2) (ha : ht p a.1 = a.2)
    (ha' : ht p a'.1 = a'.2) (hb : ht r b.1 = b.2) (hb' : ht r b'.1 = b'.2)
    (h : 0 ≤ ev y a * ev y b) (h' : 0 ≤ ev y a' * ev y b')
    (hlt : ((a.1 - O.1) * (a'.1 - O.1)) * ((b.1 - O.1) * (b'.1 - O.1)) < 0) : False := by
  rw [ev_eq hy hp ha, ev_eq hy hr hb] at h
  rw [ev_eq hy hp ha', ev_eq hy hr hb'] at h'
  have h1 : 0 < ((p.1 - y.1) * (r.1 - y.1)) ^ 2 := by
    have := mul_ne_zero (sub_ne_zero.2 hpy) (sub_ne_zero.2 hry)
    positivity
  have h3 := mul_neg_of_pos_of_neg h1 hlt
  have h2 := mul_nonneg h h'
  have e : (p.1 - y.1) * (a.1 - O.1) * ((r.1 - y.1) * (b.1 - O.1)) *
      ((p.1 - y.1) * (a'.1 - O.1) * ((r.1 - y.1) * (b'.1 - O.1))) =
      ((p.1 - y.1) * (r.1 - y.1)) ^ 2 *
        (((a.1 - O.1) * (a'.1 - O.1)) * ((b.1 - O.1) * (b'.1 - O.1))) := by ring
  rw [e] at h2
  exact absurd h2 (not_le.2 h3)

/-- A triangle on the edge `u w` of the line `p`, with apex `U`, on the lines `q`, `r`. -/
private structure Side (P : Finset Pt) (p u w q r U : Pt) : Prop where
  hq : q ∈ P
  hr : r ∈ P
  qp : q ≠ p
  rp : r ≠ p
  qu : ht q u.1 = u.2
  qU : ht q U.1 = U.2
  rw : ht r w.1 = w.2
  rU : ht r U.1 = U.2
  uw : Miss P u w
  uU : Miss P u U
  wU : Miss P w U
  side : ev p U ≠ 0

private theorem Side.symm {P : Finset Pt} {p u w q r U : Pt} (h : Side P p u w q r U) :
    Side P p w u r q U :=
  ⟨h.hr, h.hq, h.rp, h.qp, h.rw, h.rU, h.qu, h.qU, h.uw.symm, h.wU, h.uU, h.side⟩

private theorem App.side {P : Finset Pt} {p u w U : Pt} (h : App P p u w U) (hU : ev p U ≠ 0) :
    ∃ q r, Side P p u w q r U := by
  obtain ⟨⟨q, h1, h2, h3, h4⟩, ⟨r, h5, h6, h7, h8⟩, h9, h10, h11⟩ := h
  exact ⟨q, r, h1, h5, h2, h6, h3, h4, h7, h8, h9, h10, h11, hU⟩

private theorem Side.ne {P : Finset Pt} (hP : Gen P) {p u w q r U : Pt} (h : Side P p u w q r U)
    (hp : p ∈ P) (hpu : ht p u.1 = u.2) (hpw : ht p w.1 = w.2) (huw : u.1 ≠ w.1) : q ≠ r := by
  rintro rfl
  exact h.qp (eq_of_two hP h.hq hp huw h.qu h.rw hpu hpw)

private theorem two_sides {P : Finset Pt} (hP : Gen P) {p u w q r U q' r' U' : Pt} (hp : p ∈ P)
    (hpu : ht p u.1 = u.2) (hpw : ht p w.1 = w.2) (huw : u.1 ≠ w.1)
    (hu : (ptsOn P u).card = 3) (S : Side P p u w q r U) (S' : Side P p u w q' r' U')
    (hs : ev p U * ev p U' < 0) : q ≠ q' := by
  rintro rfl
  obtain ⟨y, hy, hyp, hyq, -⟩ := exists_third hu (mem_ptsOn.2 ⟨hp, hpu⟩) (mem_ptsOn.2 ⟨S.hq, S.qu⟩)
    S.qp.symm
  obtain ⟨hy, hyu⟩ := mem_ptsOn.1 hy
  have e1 := ev_eq hpu S.qu S.qU
  have e2 := ev_eq hpu S'.qu S'.qU
  refine corner (hP.ne hp hy hyp.symm) (hP.ne S.hq hy hyq.symm) hpu S.qu hyu hpw hpw S.qU S'.qU
    (S.wU y hy) (S'.wU y hy) ?_
  rw [e1, e2] at hs
  exact mul_neg_of_pos_of_neg (mul_self_pos.2 (sub_ne_zero.2 huw.symm)) (neg_of_sq hs)

private theorem same_ray {p q w U U1 : Pt} (hw : ht p w.1 = w.2) (hq : ht q w.1 = w.2)
    (h1 : ht q U.1 = U.2) (h2 : ht q U1.1 = U1.2) (h : 0 < ev p U * ev p U1) :
    0 < (U.1 - w.1) * (U1.1 - w.1) := by
  rw [ev_eq hw hq h1, ev_eq hw hq h2] at h
  exact pos_of_sq h

private theorem turn {P : Finset Pt} (hP : Gen P) {p v w x q r U q1 r1 U1 : Pt} (hp : p ∈ P)
    (hpv : ht p v.1 = v.2) (hpw : ht p w.1 = w.2) (hpx : ht p x.1 = x.2)
    (hopp : (v.1 - w.1) * (x.1 - w.1) < 0)
    (hw : (ptsOn P w).card = 3) (S : Side P p v w q r U) (S' : Side P p x w q1 r1 U1)
    (hs : 0 < ev p U * ev p U1) : r ≠ r1 := by
  rintro rfl
  obtain ⟨y, hy, hyp, hyq, -⟩ := exists_third hw (mem_ptsOn.2 ⟨hp, hpw⟩) (mem_ptsOn.2 ⟨S.hr, S.rw⟩)
    S.rp.symm
  obtain ⟨hy, hyu⟩ := mem_ptsOn.1 hy
  exact corner (hP.ne hp hy hyp.symm) (hP.ne S.hr hy hyq.symm) hpw S.rw hyu hpv hpx S.rU S'.rU
    (S.uU y hy) (S'.uU y hy) (mul_neg_of_neg_of_pos hopp (same_ray hpw S.rw S.rU S'.rU hs))

/-- The line through the apexes of two consecutive triangles on the same side of `p`. -/
private theorem next_line {P : Finset Pt} (hP : Gen P) {p v w x q r s t U U1 : Pt} (hp : p ∈ P)
    (hpv : ht p v.1 = v.2) (hpw : ht p w.1 = w.2) (hpx : ht p x.1 = x.2)
    (hopp : (v.1 - w.1) * (x.1 - w.1) < 0) (S : Side P p v w q r U) (S' : Side P p w x s t U1)
    (hrs : r ≠ s) (hw : ∀ z ∈ P, ht z w.1 = w.2 → z = p ∨ z = s ∨ z = r)
    (hs : 0 < ev p U * ev p U1) (hg : Good P r w U) (hU1 : (ptsOn P U1).card = 3) :
    ∃ c ∈ P, ht c U.1 = U.2 ∧ ht c U1.1 = U1.2 ∧ c ≠ q ∧ c ≠ r ∧ c ≠ s ∧ c ≠ t ∧ Miss P U U1 := by
  have hvw : v.1 ≠ w.1 := fun e => by simp [e] at hopp
  have hxw : x.1 ≠ w.1 := fun e => by simp [e] at hopp
  obtain ⟨hr, hwU, -, -, dw, dU, ⟨y1, hy1, A1⟩, ⟨y2, hy2, A2⟩⟩ := hg
  have hUw : U.1 ≠ w.1 := fun e => hwU (Prod.ext e.symm (by rw [← S.rw, ← S.rU, e]))
  have evv : ev r v = (p.1 - r.1) * (v.1 - w.1) := ev_eq S.rw hpw hpv
  have evv0 : ev r v ≠ 0 := by
    rw [evv]
    exact mul_ne_zero (sub_ne_zero.2 (hP.ne hp hr S.rp.symm)) (sub_ne_zero.2 hvw)
  obtain ⟨Y, hY, AY⟩ : ∃ Y, ev r v * ev r Y < 0 ∧ App P r w U Y := by
    rcases lt_or_gt_of_ne evv0 with h | h
    · exact ⟨y2, mul_neg_of_neg_of_pos h (sub_pos.2 hy2), A2⟩
    · exact ⟨y1, mul_neg_of_pos_of_neg h (sub_neg.2 hy1), A1⟩
  have evY0 : ev r Y ≠ 0 := fun h => by simp [h] at hY
  obtain ⟨z, y, SY⟩ := AY.side evY0
  have hqr := S.ne hP hp hpv hpw hvw
  have T1 : Side P r w U p q v := ⟨hp, S.hq, S.rp.symm, hqr, hpw, hpv, S.qU, S.qu, S.wU, S.uw.symm,
    S.uU.symm, evv0⟩
  have hzp : p ≠ z := two_sides hP hr S.rw S.rU hUw.symm dw T1 SY hY
  have hzs : z = s := ((hw z SY.hq SY.qu).resolve_left hzp.symm).resolve_right SY.qp
  subst hzs
  have hyq : q ≠ y := two_sides hP hr S.rU S.rw hUw dU T1.symm SY.symm hY
  have hYw : Y.1 ≠ w.1 := fun e => by
    have : Y = w := Prod.ext e (by rw [← SY.qU, ← SY.qu, e])
    rw [this] at evY0
    exact evY0 (ev_eq_zero.2 S.rw)
  have hsp1 := sub_ne_zero.2 (hP.ne S'.hq hp S'.qp)
  have evpY : ev p Y ≠ 0 := by
    rw [ev_eq hpw SY.qu SY.qU]
    exact mul_ne_zero hsp1 (sub_ne_zero.2 hYw)
  have h1 : 0 < ev p U * ev p Y := lt_of_le_of_ne (SY.wU p hp) (mul_ne_zero S.side evpY).symm
  have h2 : 0 < ev p Y * ev p U1 := pos_of_sq (mul_pos h1 hs)
  have h3 := same_ray hpw SY.qu SY.qU S'.qU h2
  have hts : t ≠ z := (S'.ne hP hp hpw hpx hxw.symm).symm
  have hys : y ≠ z := fun e => hrs (eq_of_two hP hr S'.hq hUw S.rU S.rw (e ▸ SY.rw) S'.qu)
  have h4 := SY.uU t S'.hr
  have h5 := S'.uU y SY.hr
  have hU1w : U1.1 ≠ w.1 := fun e => by simp [e] at h3
  rw [show ht t w.1 - w.2 = ev t w from rfl, show ht t Y.1 - Y.2 = ev t Y from rfl,
    ev_eq S'.rU S'.qU S'.qu, ev_eq S'.rU S'.qU SY.qU] at h4
  rw [show ht y w.1 - w.2 = ev y w from rfl, show ht y U1.1 - U1.2 = ev y U1 from rfl,
    ev_eq SY.rU SY.qU SY.qu, ev_eq SY.rU SY.qU S'.qU] at h5
  have h4' := nonneg_of_sq (sub_ne_zero.2 (hP.ne S'.hq S'.hr hts.symm)) h4
  have h5' := nonneg_of_sq (sub_ne_zero.2 (hP.ne S'.hq SY.hr hys.symm)) h5
  have hYU : Y.1 = U1.1 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨a, b⟩ | ⟨a, b⟩
    · refine le_antisymm ?_ ?_
      · by_contra hc; nlinarith [mul_pos b (sub_pos.2 (not_le.1 hc))]
      · by_contra hc; nlinarith [mul_pos a (sub_pos.2 (not_le.1 hc))]
    · refine le_antisymm ?_ ?_
      · by_contra hc; nlinarith [mul_pos_of_neg_of_neg a (sub_neg.2 (not_le.1 hc))]
      · by_contra hc; nlinarith [mul_pos_of_neg_of_neg b (sub_neg.2 (not_le.1 hc))]
  have hYU' : Y = U1 := Prod.ext hYU (by rw [← SY.qU, ← S'.qU, hYU])
  subst hYU'
  have hyt : t ≠ y := by
    have e1 : ev z x = (p.1 - z.1) * (x.1 - w.1) := ev_eq S'.qu hpw hpx
    have e2 : ev z v = (p.1 - z.1) * (v.1 - w.1) := ev_eq S'.qu hpw hpv
    have e3 : ev z U = (r.1 - z.1) * (U.1 - w.1) := ev_eq S'.qu S.rw S.rU
    have n1 := sub_ne_zero.2 (hP.ne hp S'.hq S'.qp.symm)
    have n2 := sub_ne_zero.2 (hP.ne hr S'.hq hrs)
    have n3 : ev z x ≠ 0 := by rw [e1]; exact mul_ne_zero n1 (sub_ne_zero.2 hxw)
    have n4 : ev z U ≠ 0 := by rw [e3]; exact mul_ne_zero n2 (sub_ne_zero.2 hUw)
    have n5 : ev z v ≠ 0 := by rw [e2]; exact mul_ne_zero n1 (sub_ne_zero.2 hvw)
    have m1 : 0 < ev z v * ev z U := lt_of_le_of_ne (S.uU z S'.hq) (mul_ne_zero n5 n4).symm
    have m2 : ev z v * ev z x < 0 := by
      rw [e1, e2, sq_mul_aux]; exact mul_neg_of_pos_of_neg (by positivity) hopp
    have m3 : ev z x * ev z U < 0 := neg_of_sq (mul_neg_of_neg_of_pos m2 m1)
    exact two_sides hP S'.hq S'.qU S'.qu hYw hU1
      ⟨S'.hr, hp, hts, S'.qp.symm, S'.rU, S'.rw, hpw, hpx, S'.uU.symm, S'.wU.symm, S'.uw, n3⟩
      ⟨SY.hr, hr, hys, hrs, SY.rU, SY.rw, S.rw, S.rU, S'.uU.symm, SY.wU.symm, S.wU, n4⟩ m3
  exact ⟨y, SY.hr, SY.rw, SY.rU, hyq.symm, SY.rp, hys, hyt.symm, SY.wU⟩

/-!
## The triangular lattice along a run of good edges
-/

/-- Consecutive triangles on one side of the line `p`, on the edges between the points `v i`, with
apexes `U i`; the lines through `v i` are `p`, `A i` and `B i`. -/
private structure Row (P : Finset Pt) (T : ℕ) (p : Pt) (v A B U : ℕ → Pt) : Prop where
  hp : p ∈ P
  pv : ∀ i ≤ T, ht p (v i).1 = (v i).2
  hA : ∀ i ≤ T, A i ∈ P ∧ A i ≠ p ∧ ht (A i) (v i).1 = (v i).2
  hB : ∀ i ≤ T, B i ∈ P ∧ B i ≠ p ∧ ht (B i) (v i).1 = (v i).2
  AB : ∀ i ≤ T, A i ≠ B i
  lines : ∀ i ≤ T, ∀ z ∈ P, ht z (v i).1 = (v i).2 → z = p ∨ z = A i ∨ z = B i
  ne : ∀ i, i + 1 ≤ T → (v i).1 ≠ (v (i + 1)).1
  opp : ∀ i, i + 2 ≤ T → ((v i).1 - (v (i + 1)).1) * ((v (i + 2)).1 - (v (i + 1)).1) < 0
  side : ∀ i, i + 1 ≤ T → Side P p (v i) (v (i + 1)) (A i) (B (i + 1)) (U i)
  same : ∀ i, i + 2 ≤ T → 0 < ev p (U i) * ev p (U (i + 1))

private theorem ne_of_opp {a b c : ℝ} (h : (a - b) * (c - b) < 0) : a ≠ c := fun e => by
  rw [e] at h; exact absurd h (not_lt.2 (mul_self_nonneg _))

namespace Row

variable {P : Finset Pt} {T : ℕ} {p : Pt} {v A B U : ℕ → Pt}

private theorem A_ne_A (hP : Gen P) (h : Row P T p v A B U) {i j : ℕ} (hi : i ≤ T) (hj : j ≤ T)
    (hij : (v i).1 ≠ (v j).1) : A i ≠ A j := fun e =>
  (h.hA i hi).2.1 (eq_of_two hP (h.hA i hi).1 h.hp hij (h.hA i hi).2.2 (e ▸ (h.hA j hj).2.2)
    (h.pv i hi) (h.pv j hj))

private theorem A_ne_B (hP : Gen P) (h : Row P T p v A B U) {i j : ℕ} (hi : i ≤ T) (hj : j ≤ T)
    (hij : (v i).1 ≠ (v j).1) : A i ≠ B j := fun e =>
  (h.hA i hi).2.1 (eq_of_two hP (h.hA i hi).1 h.hp hij (h.hA i hi).2.2 (e ▸ (h.hB j hj).2.2)
    (h.pv i hi) (h.pv j hj))

private theorem B_ne_B (hP : Gen P) (h : Row P T p v A B U) {i j : ℕ} (hi : i ≤ T) (hj : j ≤ T)
    (hij : (v i).1 ≠ (v j).1) : B i ≠ B j := fun e =>
  (h.hB i hi).2.1 (eq_of_two hP (h.hB i hi).1 h.hp hij (h.hB i hi).2.2 (e ▸ (h.hB j hj).2.2)
    (h.pv i hi) (h.pv j hj))

private theorem apex_mem_verts (hP : Gen P) (h : Row P T p v A B U) {i : ℕ} (hi : i + 1 ≤ T) :
    U i ∈ verts P :=
  (mem_verts hP).2 ⟨A i, (h.hA i (by omega)).1, B (i + 1), (h.hB _ hi).1,
    h.A_ne_B hP (by omega) hi (h.ne i hi), (h.side i hi).qU, (h.side i hi).rU⟩

private theorem v_mem_verts (hP : Gen P) (h : Row P T p v A B U) {i : ℕ} (hi : i ≤ T) :
    v i ∈ verts P :=
  (mem_verts hP).2 ⟨p, h.hp, A i, (h.hA i hi).1, (h.hA i hi).2.1.symm, h.pv i hi, (h.hA i hi).2.2⟩

private theorem v_ne_U (h : Row P T p v A B U) {i j : ℕ} (hi : i + 1 ≤ T) (hj : j ≤ T) :
    v j ≠ U i := fun e => (h.side i hi).side (by rw [← e]; exact ev_eq_zero.2 (h.pv j hj))

/-- The line through all the apexes of a row. -/
private theorem next (hP : Gen P) (h : Row P T p v A B U) (hT : 2 ≤ T)
    (hg : ∀ i, i + 1 ≤ T → Good P (B (i + 1)) (v (i + 1)) (U i)) :
    ∃ c ∈ P, c ≠ p ∧ (∀ i, i + 1 ≤ T → ht c (U i).1 = (U i).2 ∧ c ≠ A i ∧ c ≠ B (i + 1) ∧
        ∀ z ∈ P, ht z (U i).1 = (U i).2 → z = c ∨ z = A i ∨ z = B (i + 1)) ∧
      (∀ i, i + 2 ≤ T → Miss P (U i) (U (i + 1)) ∧ (U i).1 ≠ (U (i + 1)).1) ∧
      ∀ i, i + 3 ≤ T → ((U i).1 - (U (i + 1)).1) * ((U (i + 2)).1 - (U (i + 1)).1) < 0 := by
  have key : ∀ i, i + 2 ≤ T → ∃ c ∈ P, ht c (U i).1 = (U i).2 ∧
      ht c (U (i + 1)).1 = (U (i + 1)).2 ∧ c ≠ A i ∧ c ≠ B (i + 1) ∧ c ≠ A (i + 1) ∧
        c ≠ B (i + 2) ∧ Miss P (U i) (U (i + 1)) := fun i hi =>
    next_line hP h.hp (h.pv i (by omega)) (h.pv (i + 1) (by omega)) (h.pv (i + 2) hi) (h.opp i hi)
      (h.side i (by omega)) (h.side (i + 1) hi) (h.AB (i + 1) (by omega)).symm
      (h.lines (i + 1) (by omega)) (h.same i hi) (hg i (by omega)) (hg (i + 1) hi).2.2.2.2.2.1
  have hl : ∀ i, i + 1 ≤ T → ∀ c ∈ P, ht c (U i).1 = (U i).2 → c ≠ A i → c ≠ B (i + 1) →
      ∀ z ∈ P, ht z (U i).1 = (U i).2 → z = c ∨ z = A i ∨ z = B (i + 1) := fun i hi c hc h1 h2 h3 =>
    lines_of (hg i hi).2.2.2.2.2.1 (mem_ptsOn.2 ⟨(h.hA i (by omega)).1, (h.side i hi).qU⟩)
      (mem_ptsOn.2 ⟨(h.hB _ hi).1, (h.side i hi).rU⟩) (mem_ptsOn.2 ⟨hc, h1⟩)
      (h.A_ne_B hP (by omega) hi (h.ne i hi)) h2 h3
  obtain ⟨c, hc, h0⟩ := key 0 hT
  have main : ∀ i, i + 2 ≤ T → ht c (U i).1 = (U i).2 ∧
      ht c (U (i + 1)).1 = (U (i + 1)).2 ∧ c ≠ A i ∧ c ≠ B (i + 1) ∧ c ≠ A (i + 1) ∧
        c ≠ B (i + 2) ∧ Miss P (U i) (U (i + 1)) := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      obtain ⟨-, a2, -, -, a5, a6, -⟩ := ih (by omega)
      obtain ⟨c', hc', b⟩ := key (i + 1) hi
      have : c' = c := ((hl (i + 1) (by omega) c hc a2 a5 a6 c' hc' b.1).resolve_right (by
        rintro (e | e)
        · exact b.2.2.1 e
        · exact b.2.2.2.1 e))
      rw [← this]
      exact b
  have main' : ∀ i, i + 1 ≤ T → ht c (U i).1 = (U i).2 ∧ c ≠ A i ∧ c ≠ B (i + 1) := by
    intro i hi
    rcases i with _ | i
    · exact ⟨h0.1, h0.2.2.1, h0.2.2.2.1⟩
    · obtain ⟨-, a2, -, -, a5, a6, -⟩ := main i hi
      exact ⟨a2, a5, a6⟩
  have hcp : c ≠ p := fun e => (h.side 0 (by omega)).side (by
    rw [← e]; exact ev_eq_zero.2 h0.1)
  have cU : ∀ i j, i + 1 ≤ T → j + 1 ≤ T → U i ≠ U j → (U i).1 ≠ (U j).1 := fun i j hi hj hne e =>
    hne (Prod.ext e (by rw [← (main' i hi).1, ← (main' j hj).1, e]))
  have n1 : ∀ i, i + 2 ≤ T → (U i).1 ≠ (U (i + 1)).1 := by
    intro i hi
    refine cU i (i + 1) (by omega) (by omega) fun e => ?_
    have := hl i (by omega) c hc (main' i (by omega)).1 (main' i (by omega)).2.1
      (main' i (by omega)).2.2 (A (i + 1)) (h.hA _ (by omega)).1 (by
        rw [e]; exact (h.side (i + 1) hi).qU)
    rcases this with e | e | e
    · exact (main' (i + 1) hi).2.1 e.symm
    · exact h.A_ne_A hP (by omega) (by omega) (h.ne i (by omega)) e.symm
    · exact h.AB (i + 1) (by omega) e
  refine ⟨c, hc, hcp, fun i hi => ⟨(main' i hi).1, (main' i hi).2.1, (main' i hi).2.2,
    hl i hi c hc (main' i hi).1 (main' i hi).2.1 (main' i hi).2.2⟩,
    fun i hi => ⟨(main i hi).2.2.2.2.2.2, n1 i hi⟩, fun i hi => ?_⟩
  have n2 : (U i).1 ≠ (U (i + 2)).1 := by
    refine cU i (i + 2) (by omega) (by omega) fun e => ?_
    have := hl i (by omega) c hc (main' i (by omega)).1 (main' i (by omega)).2.1
      (main' i (by omega)).2.2 (A (i + 2)) (h.hA _ (by omega)).1 (by
        rw [e]; exact (h.side (i + 2) hi).qU)
    rcases this with e | e | e
    · exact (main' (i + 2) hi).2.1 e.symm
    · exact h.A_ne_A hP (by omega) (by omega) (ne_of_opp (h.opp i (by omega))) e.symm
    · exact h.A_ne_B hP (by omega) (by omega) (h.ne (i + 1) (by omega)).symm e
  have m1 := (main (i + 1) hi).2.2.2.2.2.2 (A i) (h.hA i (by omega)).1
  have m2 := (main i (by omega)).2.2.2.2.2.2 (A (i + 2)) (h.hA _ (by omega)).1
  have c0 := (main' i (by omega)).1
  have c1 := (main' (i + 1) (by omega)).1
  have c2 := (main' (i + 2) (by omega)).1
  rw [show ht (A i) (U (i + 1)).1 - (U (i + 1)).2 = ev (A i) (U (i + 1)) from rfl,
    show ht (A i) (U (i + 2)).1 - (U (i + 2)).2 = ev (A i) (U (i + 2)) from rfl,
    ev_eq (h.side i (by omega)).qU c0 c1, ev_eq (h.side i (by omega)).qU c0 c2] at m1
  rw [show ht (A (i + 2)) (U i).1 - (U i).2 = ev (A (i + 2)) (U i) from rfl,
    show ht (A (i + 2)) (U (i + 1)).1 - (U (i + 1)).2 = ev (A (i + 2)) (U (i + 1)) from rfl,
    ev_eq (h.side (i + 2) (by omega)).qU c2 c0, ev_eq (h.side (i + 2) (by omega)).qU c2 c1] at m2
  have m1' := nonneg_of_sq (sub_ne_zero.2 (hP.ne hc (h.hA i (by omega)).1
    (main' i (by omega)).2.1)) m1
  have m2' := nonneg_of_sq (sub_ne_zero.2 (hP.ne hc (h.hA (i + 2) (by omega)).1
    (main' (i + 2) (by omega)).2.1)) m2
  have n3 := n1 i (by omega)
  have n4 := n1 (i + 1) (by omega)
  by_contra hc'
  rcases lt_or_gt_of_ne n3 with e1 | e1 <;> rcases lt_or_gt_of_ne n4 with e2 | e2
  · nlinarith [mul_pos (sub_pos.2 e1) (sub_pos.2 e2)]
  · rcases lt_or_gt_of_ne n2 with e3 | e3
    · nlinarith [mul_pos (sub_pos.2 e3) (sub_pos.2 e2)]
    · nlinarith [mul_pos (sub_pos.2 e3) (sub_pos.2 e1)]
  · rcases lt_or_gt_of_ne n2 with e3 | e3
    · nlinarith [mul_pos (sub_pos.2 e3) (sub_pos.2 e1)]
    · nlinarith [mul_pos (sub_pos.2 e3) (sub_pos.2 e2)]
  · nlinarith [mul_pos (sub_pos.2 e1) (sub_pos.2 e2)]

/-- The row of triangles on the far side of the line through the apexes of a row. -/
private theorem second (hP : Gen P) (h : Row P T p v A B U) (hT : 2 ≤ T)
    {c : Pt} (hc : c ∈ P) (hcp : c ≠ p)
    (h1 : ∀ i, i + 1 ≤ T → ht c (U i).1 = (U i).2 ∧ c ≠ A i ∧ c ≠ B (i + 1) ∧
        ∀ z ∈ P, ht z (U i).1 = (U i).2 → z = c ∨ z = A i ∨ z = B (i + 1))
    (h2 : ∀ i, i + 2 ≤ T → Miss P (U i) (U (i + 1)) ∧ (U i).1 ≠ (U (i + 1)).1)
    (h3 : ∀ i, i + 3 ≤ T → ((U i).1 - (U (i + 1)).1) * ((U (i + 2)).1 - (U (i + 1)).1) < 0)
    (hg : ∀ i, i + 2 ≤ T → Good P c (U i) (U (i + 1))) :
    ∃ W, Row P (T - 1) c U A (fun i => B (i + 1)) W := by
  have hcv : ∀ i, i + 2 ≤ T → ev c (v (i + 1)) ≠ 0 := by
    intro i hi e
    rcases h.lines (i + 1) (by omega) c hc (ev_eq_zero.1 e) with e | e | e
    · exact hcp e
    · exact (h1 (i + 1) hi).2.1 e
    · exact (h1 i (by omega)).2.2.1 e
  have key : ∀ i, ∃ W, i + 2 ≤ T → Side P c (U i) (U (i + 1)) (A i) (B (i + 2)) W ∧
      ev c (v (i + 1)) * ev c W < 0 := by
    intro i
    by_cases hi : i + 2 ≤ T
    · obtain ⟨-, -, -, -, d1, d2, ⟨y1, hy1, A1⟩, ⟨y2, hy2, A2⟩⟩ := hg i hi
      obtain ⟨W, hW, AW⟩ : ∃ W, ev c (v (i + 1)) * ev c W < 0 ∧ App P c (U i) (U (i + 1)) W := by
        rcases lt_or_gt_of_ne (hcv i hi) with h | h
        · exact ⟨y2, mul_neg_of_neg_of_pos h (sub_pos.2 hy2), A2⟩
        · exact ⟨y1, mul_neg_of_pos_of_neg h (sub_neg.2 hy1), A1⟩
      obtain ⟨q, r, SW⟩ := AW.side fun h => by simp [h] at hW
      have S1 := h.side i (by omega)
      have S2 := h.side (i + 1) hi
      have S0 : Side P c (U i) (U (i + 1)) (B (i + 1)) (A (i + 1)) (v (i + 1)) :=
        ⟨S1.hr, S2.hq, (h1 i (by omega)).2.2.1.symm, (h1 (i + 1) hi).2.1.symm, S1.rU, S1.rw, S2.qU,
          S2.qu, (h2 i hi).1, S1.wU.symm, S2.uU.symm, hcv i hi⟩
      have e1 := two_sides hP hc (h1 i (by omega)).1 (h1 (i + 1) hi).1 (h2 i hi).2 d1 S0 SW hW
      have e2 := two_sides hP hc (h1 (i + 1) hi).1 (h1 i (by omega)).1 (h2 i hi).2.symm d2 S0.symm
        SW.symm hW
      have e3 : q = A i := (((h1 i (by omega)).2.2.2 q SW.hq SW.qu).resolve_left
        SW.qp).resolve_right e1.symm
      have e4 : r = B (i + 2) := (((h1 (i + 1) hi).2.2.2 r SW.hr SW.rw).resolve_left
        SW.rp).resolve_left e2.symm
      rw [← e3, ← e4]
      exact ⟨W, fun _ => ⟨SW, hW⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose W hW using key
  refine ⟨W, hc, fun i hi => (h1 i (by omega)).1, fun i hi => ⟨(h.hA i (by omega)).1,
    (h1 i (by omega)).2.1.symm, (h.side i (by omega)).qU⟩, fun i hi => ⟨(h.hB _ (by omega)).1,
    (h1 i (by omega)).2.2.1.symm, (h.side i (by omega)).rU⟩,
    fun i hi => h.A_ne_B hP (by omega) (by omega) (h.ne i (by omega)),
    fun i hi => (h1 i (by omega)).2.2.2, fun i hi => (h2 i (by omega)).2,
    fun i hi => h3 i (by omega), fun i hi => (hW i (by omega)).1, fun i hi => ?_⟩
  have a := (hW i (by omega)).2
  have b := (hW (i + 1) (by omega)).2
  have c' : 0 < ev c (v (i + 1)) * ev c (v (i + 2)) :=
    lt_of_le_of_ne ((h.side (i + 1) (by omega)).uw c hc)
      (mul_ne_zero (hcv i (by omega)) (hcv (i + 1) (by omega))).symm
  have d : ev c (v (i + 2)) * ev c (W i) < 0 := neg_of_sq (mul_neg_of_pos_of_neg c' a)
  exact pos_of_sq (mul_pos_of_neg_of_neg d b)

end Row

/-!
## Plane curves of degree at most three
-/

/-- The affine function with coefficients `l`. -/
private def lin (l : Fin 3 → ℝ) (p : Pt) : ℝ := l 0 + l 1 * p.1 + l 2 * p.2

/-- The quadratic polynomial with coefficients `q`. -/
private def quad (q : Fin 6 → ℝ) (p : Pt) : ℝ :=
  q 0 + q 1 * p.1 + q 2 * p.2 + q 3 * p.1 ^ 2 + q 4 * (p.1 * p.2) + q 5 * p.2 ^ 2

/-- The cubic polynomial with coefficients `c`. -/
private def cub (c : Fin 10 → ℝ) (p : Pt) : ℝ :=
  c 0 + c 1 * p.1 + c 2 * p.2 + c 3 * p.1 ^ 2 + c 4 * (p.1 * p.2) + c 5 * p.2 ^ 2 +
    c 6 * p.1 ^ 3 + c 7 * (p.1 ^ 2 * p.2) + c 8 * (p.1 * p.2 ^ 2) + c 9 * p.2 ^ 3

/-- `f` is an affine function. -/
private def IsLin (f : Pt → ℝ) : Prop := ∃ l, ∀ p, f p = lin l p

/-- `f` is a polynomial of degree at most two. -/
private def IsQuad (f : Pt → ℝ) : Prop := ∃ q, ∀ p, f p = quad q p

/-- `f` is a polynomial of degree at most three. -/
private def IsCub (f : Pt → ℝ) : Prop := ∃ c, ∀ p, f p = cub c p

/-- The equation of the line `v`. -/
private def lnf (v : Pt) (p : Pt) : ℝ := p.2 - v.1 * p.1 - v.2

private theorem lnf_eq_zero {v p : Pt} : lnf v p = 0 ↔ ht p v.1 = v.2 := by
  unfold lnf ht; constructor <;> intro h <;> linarith

private theorem isLin_lnf (v : Pt) : IsLin (lnf v) :=
  ⟨![-v.2, -v.1, 1], fun p => by simp [lnf, lin]; ring⟩

private theorem IsQuad.isCub {f : Pt → ℝ} (h : IsQuad f) : IsCub f := by
  obtain ⟨l, hl⟩ := h
  refine ⟨![l 0, l 1, l 2, l 3, l 4, l 5, 0, 0, 0, 0], fun p => ?_⟩
  rw [hl]; simp [cub, quad]

private theorem IsLin.mul {f g : Pt → ℝ} (hf : IsLin f) (hg : IsLin g) :
    IsQuad fun p => f p * g p := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨![l 0 * m 0, l 0 * m 1 + l 1 * m 0, l 0 * m 2 + l 2 * m 0, l 1 * m 1,
    l 1 * m 2 + l 2 * m 1, l 2 * m 2], fun p => ?_⟩
  simp only [hl, hm]; simp [lin, quad]; ring

private theorem IsLin.mul_quad {f g : Pt → ℝ} (hf : IsLin f) (hg : IsQuad g) :
    IsCub fun p => f p * g p := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨![l 0 * q 0, l 0 * q 1 + l 1 * q 0, l 0 * q 2 + l 2 * q 0, l 0 * q 3 + l 1 * q 1,
    l 0 * q 4 + l 1 * q 2 + l 2 * q 1, l 0 * q 5 + l 2 * q 2, l 1 * q 3, l 1 * q 4 + l 2 * q 3,
    l 1 * q 5 + l 2 * q 4, l 2 * q 5], fun p => ?_⟩
  simp only [hl, hq]; simp [lin, quad, cub]; ring

private theorem IsCub.sub_smul {f g : Pt → ℝ} (hf : IsCub f) (hg : IsCub g) (t : ℝ) :
    IsCub fun p => f p - t * g p := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun i => c i - t * d i, fun p => by simp only [hc, hd, cub]; ring⟩

private theorem poly1_zero {a b x y : ℝ} (hxy : x ≠ y) (h1 : a + b * x = 0) (h2 : a + b * y = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    have : b * (x - y) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hxy)
  subst hb
  exact ⟨by linarith, rfl⟩

private theorem poly2_zero {a b c x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : a + b * x + c * x ^ 2 = 0) (h2 : a + b * y + c * y ^ 2 = 0)
    (h3 : a + b * z + c * z ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : b + c * x + c * y = 0 := by
    have : (x - y) * (b + c * x + c * y) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
  have e2 : b + c * x + c * z = 0 := by
    have : (x - z) * (b + c * x + c * z) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz)
  have hc : c = 0 := by
    have : c * (y - z) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hyz)
  subst hc
  have hb : b = 0 := by linarith
  subst hb
  exact ⟨by linarith, rfl, rfl⟩

private theorem poly3_zero {a b c d x y z w : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w)
    (h1 : a + b * x + c * x ^ 2 + d * x ^ 3 = 0) (h2 : a + b * y + c * y ^ 2 + d * y ^ 3 = 0)
    (h3 : a + b * z + c * z ^ 2 + d * z ^ 3 = 0) (h4 : a + b * w + c * w ^ 2 + d * w ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have key : ∀ t, x ≠ t → a + b * t + c * t ^ 2 + d * t ^ 3 = 0 →
      (b + c * x + d * x ^ 2) + (c + d * x) * t + d * t ^ 2 = 0 := by
    intro t ht h
    have : (x - t) * ((b + c * x + d * x ^ 2) + (c + d * x) * t + d * t ^ 2) = 0 := by
      linear_combination h1 - h
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht)
  obtain ⟨e1, e2, rfl⟩ := poly2_zero hyz hyw hzw (key y hxy h2) (key z hxz h3) (key w hxw h4)
  have hc : c = 0 := by linarith
  subst hc
  have hb : b = 0 := by linarith
  subst hb
  exact ⟨by linarith, rfl, rfl, rfl⟩

/-- An affine function vanishing at two points of a line is a multiple of its equation. -/
private theorem IsLin.of_line {f : Pt → ℝ} (hf : IsLin f) {v p q : Pt} (hpq : p.1 ≠ q.1)
    (h1 : lnf v p = 0) (h2 : lnf v q = 0) (f1 : f p = 0) (f2 : f q = 0) :
    ∃ t : ℝ, ∀ p, f p = lnf v p * t := by
  obtain ⟨l, hl⟩ := hf
  have e : ∀ p : Pt, lnf v p = 0 → f p = 0 → (l 0 + l 2 * v.2) + (l 1 + l 2 * v.1) * p.1 = 0 := by
    intro p h h'
    rw [hl] at h'
    simp only [lin, lnf] at h h'
    linear_combination h' - l 2 * h
  obtain ⟨e1, e2⟩ := poly1_zero hpq (e p h1 f1) (e q h2 f2)
  exact ⟨l 2, fun p => by rw [hl]; simp only [lin, lnf]; linear_combination e1 + p.1 * e2⟩

/-- A quadratic polynomial vanishing at three points of a line is divisible by its equation. -/
private theorem IsQuad.of_line {f : Pt → ℝ} (hf : IsQuad f) {v p q r : Pt} (hpq : p.1 ≠ q.1)
    (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1)
    (h1 : lnf v p = 0) (h2 : lnf v q = 0) (h3 : lnf v r = 0) (f1 : f p = 0) (f2 : f q = 0)
    (f3 : f r = 0) : ∃ g, IsLin g ∧ ∀ p, f p = lnf v p * g p := by
  obtain ⟨l, hl⟩ := hf
  have e : ∀ p : Pt, lnf v p = 0 → f p = 0 → (l 0 + l 2 * v.2 + l 5 * v.2 ^ 2) +
      (l 1 + l 2 * v.1 + l 4 * v.2 + 2 * l 5 * v.1 * v.2) * p.1 +
      (l 3 + l 4 * v.1 + l 5 * v.1 ^ 2) * p.1 ^ 2 = 0 := by
    intro p h h'
    have h : p.2 = v.1 * p.1 + v.2 := by simp only [lnf] at h; linarith
    rw [hl] at h'
    simp only [quad, h] at h'
    linear_combination h'
  obtain ⟨e1, e2, e3⟩ := poly2_zero hpq hpr hqr (e p h1 f1) (e q h2 f2) (e r h3 f3)
  refine ⟨_, ⟨![l 2 + l 5 * v.2, l 4 + l 5 * v.1, l 5], fun p => rfl⟩, fun p => ?_⟩
  rw [hl]; simp only [quad, lnf, lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination e1 + p.1 * e2 + p.1 ^ 2 * e3

/-- A cubic polynomial vanishing at four points of a line is divisible by its equation. -/
private theorem IsCub.of_line {f : Pt → ℝ} (hf : IsCub f) {v p q r s : Pt} (hpq : p.1 ≠ q.1)
    (hpr : p.1 ≠ r.1) (hqr : q.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqs : q.1 ≠ s.1) (hrs : r.1 ≠ s.1)
    (h1 : lnf v p = 0) (h2 : lnf v q = 0) (h3 : lnf v r = 0) (h4 : lnf v s = 0) (f1 : f p = 0)
    (f2 : f q = 0) (f3 : f r = 0) (f4 : f s = 0) :
    ∃ g, IsQuad g ∧ ∀ p, f p = lnf v p * g p := by
  obtain ⟨l, hl⟩ := hf
  have e : ∀ p : Pt, lnf v p = 0 → f p = 0 →
      (l 0 + l 2 * v.2 + l 5 * v.2 ^ 2 + l 9 * v.2 ^ 3) +
      (l 1 + l 2 * v.1 + l 4 * v.2 + 2 * l 5 * v.1 * v.2 + l 8 * v.2 ^ 2 +
        3 * l 9 * v.1 * v.2 ^ 2) * p.1 +
      (l 3 + l 4 * v.1 + l 5 * v.1 ^ 2 + l 7 * v.2 + 2 * l 8 * v.1 * v.2 +
        3 * l 9 * v.1 ^ 2 * v.2) * p.1 ^ 2 +
      (l 6 + l 7 * v.1 + l 8 * v.1 ^ 2 + l 9 * v.1 ^ 3) * p.1 ^ 3 = 0 := by
    intro p h h'
    have h : p.2 = v.1 * p.1 + v.2 := by simp only [lnf] at h; linarith
    rw [hl] at h'
    simp only [cub, h] at h'
    linear_combination h'
  obtain ⟨e1, e2, e3, e4⟩ := poly3_zero hpq hpr hqr hps hqs hrs (e p h1 f1) (e q h2 f2) (e r h3 f3)
    (e s h4 f4)
  refine ⟨_, ⟨![l 2 + l 5 * v.2 + l 9 * v.2 ^ 2, l 4 + l 5 * v.1 + l 8 * v.2 + 2 * l 9 * v.1 * v.2,
    l 5 + l 9 * v.2, l 7 + l 8 * v.1 + l 9 * v.1 ^ 2, l 8 + l 9 * v.1, l 9], fun p => rfl⟩,
    fun p => ?_⟩
  rw [hl]; simp only [quad, lnf, cub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination e1 + p.1 * e2 + p.1 ^ 2 * e3 + p.1 ^ 3 * e4

/-- There is a fourth point on every line. -/
private theorem exists_point (v : Pt) (a b c : ℝ) :
    ∃ z : Pt, lnf v z = 0 ∧ a ≠ z.1 ∧ b ≠ z.1 ∧ c ≠ z.1 := by
  obtain ⟨x, hx⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ)) {a, b, c}
  simp only [Set.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hx
  exact ⟨(x, v.1 * x + v.2), by simp [lnf], Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2⟩

/-- Cayley-Bacharach for a grid: `xij` lies on the row `Ri` and on the column `Cj`. A cubic through
eight of the points passes through the ninth. -/
private theorem IsCub.grid {f : Pt → ℝ} (hf : IsCub f)
    {x11 x12 x13 x21 x22 x23 x31 x32 x33 R1 R2 R3 C1 C2
    C3 : Pt}
    (r11 : lnf R1 x11 = 0) (r12 : lnf R1 x12 = 0) (r13 : lnf R1 x13 = 0)
    (r21 : lnf R2 x21 = 0) (r22 : lnf R2 x22 = 0) (r23 : lnf R2 x23 = 0)
    (r31 : lnf R3 x31 = 0) (r32 : lnf R3 x32 = 0) (r33 : lnf R3 x33 = 0)
    (c11 : lnf C1 x11 = 0) (c21 : lnf C1 x21 = 0) (c31 : lnf C1 x31 = 0)
    (c12 : lnf C2 x12 = 0) (c22 : lnf C2 x22 = 0) (c32 : lnf C2 x32 = 0)
    (c13 : lnf C3 x13 = 0) (c23 : lnf C3 x23 = 0) (c33 : lnf C3 x33 = 0)
    (d11 : x11.1 ≠ x21.1) (d12 : x11.1 ≠ x31.1) (d13 : x21.1 ≠ x31.1)
    (d21 : x12.1 ≠ x22.1) (d22 : x12.1 ≠ x32.1) (d23 : x22.1 ≠ x32.1)
    (d31 : x13.1 ≠ x23.1)
    (n12 : lnf C1 x12 ≠ 0) (n22 : lnf C1 x22 ≠ 0) (n32 : lnf C1 x32 ≠ 0)
    (n13 : lnf C1 x13 ≠ 0) (n23 : lnf C1 x23 ≠ 0)
    (m13 : lnf C2 x13 ≠ 0) (m23 : lnf C2 x23 ≠ 0)
    (f11 : f x11 = 0) (f12 : f x12 = 0) (f13 : f x13 = 0) (f21 : f x21 = 0) (f22 : f x22 = 0)
    (f23 : f x23 = 0) (f31 : f x31 = 0) (f32 : f x32 = 0) : f x33 = 0 := by
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := exists_point C1 x11.1 x21.1 x31.1
  have aux : ∀ {R a b : Pt}, lnf R a = 0 → lnf R b = 0 → lnf C1 a = 0 → lnf C1 b ≠ 0 →
      a.1 ≠ z.1 → lnf R z ≠ 0 := by
    intro R a b h1 h2 h3 h4 h5 h6
    refine h4 ?_
    simp only [lnf] at *
    have e : (R.1 - C1.1) * (a.1 - z.1) = 0 := by linear_combination h3 - h1 - hz + h6
    have e1 : R.1 = C1.1 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 h5))
    have e2 : R.2 = C1.2 := by rw [e1] at h6; linarith
    rw [e1, e2] at h2; linarith
  have hR1 := aux r11 r12 c11 n12 hz1
  have hR2 := aux r21 r22 c21 n22 hz2
  have hR3 := aux r31 r32 c31 n32 hz3
  set r : Pt → ℝ := fun p => lnf R1 p * (lnf R2 p * lnf R3 p) with hr
  have hrc : IsCub r := (isLin_lnf R1).mul_quad ((isLin_lnf R2).mul (isLin_lnf R3))
  have hrz : r z ≠ 0 := mul_ne_zero hR1 (mul_ne_zero hR2 hR3)
  set g : Pt → ℝ := fun p => f p - f z / r z * r p with hg
  have hgc : IsCub g := hf.sub_smul hrc _
  have g0 : ∀ p, f p = 0 → r p = 0 → g p = 0 := fun p h1 h2 => by simp [hg, h1, h2]
  have hgz : g z = 0 := by simp only [hg]; rw [div_mul_cancel₀ _ hrz, sub_self]
  have q11 := g0 x11 f11 (by simp [hr, r11])
  have q12 := g0 x12 f12 (by simp [hr, r12])
  have q13 := g0 x13 f13 (by simp [hr, r13])
  have q21 := g0 x21 f21 (by simp [hr, r21])
  have q22 := g0 x22 f22 (by simp [hr, r22])
  have q23 := g0 x23 f23 (by simp [hr, r23])
  have q31 := g0 x31 f31 (by simp [hr, r31])
  have q32 := g0 x32 f32 (by simp [hr, r32])
  obtain ⟨h, hh, e1⟩ := hgc.of_line d11 d12 d13 hz1 hz2 hz3 c11 c21 c31 hz q11 q21 q31 hgz
  have p12 : h x12 = 0 := by rw [e1] at q12; exact (mul_eq_zero.1 q12).resolve_left n12
  have p22 : h x22 = 0 := by rw [e1] at q22; exact (mul_eq_zero.1 q22).resolve_left n22
  have p32 : h x32 = 0 := by rw [e1] at q32; exact (mul_eq_zero.1 q32).resolve_left n32
  have p13 : h x13 = 0 := by rw [e1] at q13; exact (mul_eq_zero.1 q13).resolve_left n13
  have p23 : h x23 = 0 := by rw [e1] at q23; exact (mul_eq_zero.1 q23).resolve_left n23
  obtain ⟨k, hk, e2⟩ := hh.of_line d21 d22 d23 c12 c22 c32 p12 p22 p32
  have s13 : k x13 = 0 := by rw [e2] at p13; exact (mul_eq_zero.1 p13).resolve_left m13
  have s23 : k x23 = 0 := by rw [e2] at p23; exact (mul_eq_zero.1 p23).resolve_left m23
  obtain ⟨t, e3⟩ := hk.of_line d31 c13 c23 s13 s23
  have : g x33 = 0 := by rw [e1, e2, e3, c33]; ring
  simpa [hg, hr, r33] using this

/-- Nine points lie on a nonzero cubic. -/
private theorem exists_cub (x : Fin 9 → Pt) : ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ ∀ i, cub c (x i) = 0 := by
  let T : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun c i => cub c (x i)
      map_add' := fun c d => by ext i; simp only [cub, Pi.add_apply]; ring
      map_smul' := fun t c => by
        ext i; simp only [cub, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have h : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨c, hc0, fun i => congrFun (LinearMap.mem_ker.1 hc) i⟩

/-!
## Runs of good edges lie on cubics
-/

private theorem meet {P : Finset Pt} (hP : Gen P) {y z O O' : Pt} (hy : y ∈ P) (hz : z ∈ P)
    (hyz : y ≠ z)
    (h1 : ht y O.1 = O.2) (h2 : ht z O.1 = O.2) (h3 : ht y O'.1 = O'.2) (h4 : ht z O'.1 = O'.2) :
    O = O' := by
  by_contra hne
  refine hyz (eq_of_two hP hy hz (fun e => hne (Prod.ext e ?_)) h1 h3 h2 h4)
  rw [← h1, ← h3, e]

/-- The two rows of triangles along a run of good edges. -/
private theorem exists_rows {P : Finset Pt} (hP : Gen P) {p : Pt} {T : ℕ} {v : ℕ → Pt} (hT : 1 ≤ T)
    (hv : ∀ i, i + 1 ≤ T → (v i).1 < (v (i + 1)).1)
    (hg : ∀ i, i + 1 ≤ T → Good P p (v i) (v (i + 1))) :
    ∃ A B U D, Row P T p v A B U ∧ Row P T p v B A D ∧ (∀ i, i + 1 ≤ T → ev p (U i) < 0) ∧
      ∀ i, i + 1 ≤ T → 0 < ev p (D i) := by
  have key : ∀ i, ∃ q r U q' r' D, i + 1 ≤ T → Side P p (v i) (v (i + 1)) q r U ∧ ev p U < 0 ∧
      Side P p (v i) (v (i + 1)) q' r' D ∧ 0 < ev p D := by
    intro i
    by_cases hi : i + 1 ≤ T
    · obtain ⟨-, -, -, -, -, -, ⟨x, h1, h2⟩, ⟨y, h3, h4⟩⟩ := hg i hi
      have h1 : ev p x < 0 := sub_neg.2 h1
      have h3 : 0 < ev p y := sub_pos.2 h3
      obtain ⟨q, r, S⟩ := h2.side h1.ne
      obtain ⟨q', r', S'⟩ := h4.side h3.ne'
      exact ⟨q, r, x, q', r', y, fun _ => ⟨S, h1, S', h3⟩⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun h => absurd h hi⟩
  choose q r U q' r' D hS using key
  have hp : p ∈ P := (hg 0 hT).1
  have pv : ∀ i ≤ T, ht p (v i).1 = (v i).2 := by
    intro i hi
    rcases i with _ | i
    · exact (hg 0 hT).2.2.1
    · exact (hg i hi).2.2.2.1
  have hop : ∀ i, i + 2 ≤ T → ((v i).1 - (v (i + 1)).1) * ((v (i + 2)).1 - (v (i + 1)).1) < 0 :=
    fun i hi => mul_neg_of_neg_of_pos (sub_neg.2 (hv i (by omega))) (sub_pos.2 (hv (i + 1) hi))
  have hUD : ∀ i, i + 1 ≤ T → ev p (U i) * ev p (D i) < 0 := fun i hi =>
    mul_neg_of_neg_of_pos (hS i hi).2.1 (hS i hi).2.2.2
  have qq : ∀ i, i + 1 ≤ T → q i ≠ q' i := fun i hi =>
    two_sides hP hp (pv i (by omega)) (pv _ hi) (hv i hi).ne (hg i hi).2.2.2.2.1 (hS i hi).1
      (hS i hi).2.2.1 (hUD i hi)
  have rr : ∀ i, i + 1 ≤ T → r i ≠ r' i := fun i hi =>
    two_sides hP hp (pv _ hi) (pv i (by omega)) (hv i hi).ne' (hg i hi).2.2.2.2.2.1 (hS i hi).1.symm
      (hS i hi).2.2.1.symm (hUD i hi)
  have l1 : ∀ i, i + 1 ≤ T → ∀ z ∈ P, ht z (v i).1 = (v i).2 → z = p ∨ z = q i ∨ z = q' i :=
    fun i hi => lines_of (hg i hi).2.2.2.2.1 (mem_ptsOn.2 ⟨(hS i hi).1.hq, (hS i hi).1.qu⟩)
      (mem_ptsOn.2 ⟨(hS i hi).2.2.1.hq, (hS i hi).2.2.1.qu⟩) (mem_ptsOn.2 ⟨hp, pv i (by omega)⟩)
      (qq i hi) (hS i hi).1.qp.symm (hS i hi).2.2.1.qp.symm
  have l2 : ∀ i, i + 1 ≤ T → ∀ z ∈ P, ht z (v (i + 1)).1 = (v (i + 1)).2 →
      z = p ∨ z = r' i ∨ z = r i :=
    fun i hi => lines_of (hg i hi).2.2.2.2.2.1
      (mem_ptsOn.2 ⟨(hS i hi).2.2.1.hr, (hS i hi).2.2.1.rw⟩)
      (mem_ptsOn.2 ⟨(hS i hi).1.hr, (hS i hi).1.rw⟩) (mem_ptsOn.2 ⟨hp, pv _ hi⟩)
      (rr i hi).symm (hS i hi).2.2.1.rp.symm (hS i hi).1.rp.symm
  have t1 : ∀ i, i + 2 ≤ T → r i = q' (i + 1) := by
    intro i hi
    have := turn hP hp (pv i (by omega)) (pv (i + 1) (by omega)) (pv (i + 2) hi) (hop i hi)
      (hg (i + 1) hi).2.2.2.2.1 (hS i (by omega)).1 (hS (i + 1) hi).1.symm
      (mul_pos_of_neg_of_neg (hS i (by omega)).2.1 (hS (i + 1) hi).2.1)
    exact ((l1 (i + 1) hi _ (hS i (by omega)).1.hr (hS i (by omega)).1.rw).resolve_left
      (hS i (by omega)).1.rp).resolve_left this
  have t2 : ∀ i, i + 2 ≤ T → r' i = q (i + 1) := by
    intro i hi
    have := turn hP hp (pv i (by omega)) (pv (i + 1) (by omega)) (pv (i + 2) hi) (hop i hi)
      (hg (i + 1) hi).2.2.2.2.1 (hS i (by omega)).2.2.1 (hS (i + 1) hi).2.2.1.symm
      (mul_pos (hS i (by omega)).2.2.2 (hS (i + 1) hi).2.2.2)
    exact ((l1 (i + 1) hi _ (hS i (by omega)).2.2.1.hr (hS i (by omega)).2.2.1.rw).resolve_left
      (hS i (by omega)).2.2.1.rp).resolve_right this
  set A : ℕ → Pt := fun i => if i + 1 ≤ T then q i else r' (i - 1) with hA
  set B : ℕ → Pt := fun i => if i + 1 ≤ T then q' i else r (i - 1) with hB
  have a1 : ∀ i, i + 1 ≤ T → A i = q i := fun i hi => by simp only [hA, hi, ↓reduceIte]
  have b1 : ∀ i, i + 1 ≤ T → B i = q' i := fun i hi => by simp only [hB, hi, ↓reduceIte]
  have a2 : ∀ i, i + 1 ≤ T → A (i + 1) = r' i := fun i hi => by
    by_cases h : i + 2 ≤ T
    · rw [a1 _ h, t2 i h]
    · simp only [hA, h, ↓reduceIte, Nat.add_sub_cancel]
  have b2 : ∀ i, i + 1 ≤ T → B (i + 1) = r i := fun i hi => by
    by_cases h : i + 2 ≤ T
    · rw [b1 _ h, t1 i h]
    · simp only [hB, h, ↓reduceIte, Nat.add_sub_cancel]
  have fA : ∀ i ≤ T, A i ∈ P ∧ A i ≠ p ∧ ht (A i) (v i).1 = (v i).2 := by
    intro i hi
    by_cases h : i + 1 ≤ T
    · rw [a1 i h]; exact ⟨(hS i h).1.hq, (hS i h).1.qp, (hS i h).1.qu⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [a2 j hi]; exact ⟨(hS j hi).2.2.1.hr, (hS j hi).2.2.1.rp, (hS j hi).2.2.1.rw⟩
  have fB : ∀ i ≤ T, B i ∈ P ∧ B i ≠ p ∧ ht (B i) (v i).1 = (v i).2 := by
    intro i hi
    by_cases h : i + 1 ≤ T
    · rw [b1 i h]; exact ⟨(hS i h).2.2.1.hq, (hS i h).2.2.1.qp, (hS i h).2.2.1.qu⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [b2 j hi]; exact ⟨(hS j hi).1.hr, (hS j hi).1.rp, (hS j hi).1.rw⟩
  have fAB : ∀ i ≤ T, A i ≠ B i ∧ ∀ z ∈ P, ht z (v i).1 = (v i).2 → z = p ∨ z = A i ∨ z = B i := by
    intro i hi
    by_cases h : i + 1 ≤ T
    · rw [a1 i h, b1 i h]; exact ⟨qq i h, l1 i h⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [a2 j hi, b2 j hi]; exact ⟨(rr j hi).symm, l2 j hi⟩
  refine ⟨A, B, U, D, ⟨hp, pv, fA, fB, fun i hi => (fAB i hi).1, fun i hi => (fAB i hi).2,
    fun i hi => (hv i hi).ne, hop, fun i hi => ?_, fun i hi => ?_⟩, ⟨hp, pv, fB, fA,
    fun i hi => (fAB i hi).1.symm, fun i hi z hz h => ?_,
    fun i hi => (hv i hi).ne, hop, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => (hS i hi).2.1,
    fun i hi => (hS i hi).2.2.2⟩
  · rw [a1 i hi, b2 i hi]; exact (hS i hi).1
  · exact mul_pos_of_neg_of_neg (hS i (by omega)).2.1 (hS (i + 1) hi).2.1
  · rcases (fAB i hi).2 z hz h with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  · rw [b1 i hi, a2 i hi]; exact (hS i hi).2.2.1
  · exact mul_pos (hS i (by omega)).2.2.2 (hS (i + 1) hi).2.2.2

/-- One step of the propagation of a cubic along a run, on the lines through `p`, `c`, `d`. -/
private theorem step_one {P : Finset Pt} (hP : Gen P) {f : Pt → ℝ} (hf : IsCub f) {k : ℕ}
    {p c d : Pt} {v U D A B : ℕ → Pt} (hp : p ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hA : ∀ i ≤ k + 2, A i ∈ P) (hB : ∀ i ≤ k + 2, B i ∈ P)
    (hv : ∀ i ≤ k + 2, ht p (v i).1 = (v i).2 ∧ ht (A i) (v i).1 = (v i).2 ∧
      ht (B i) (v i).1 = (v i).2)
    (hU : ∀ i ≤ k + 1, (ht c (U i).1 = (U i).2 ∧ ht (A i) (U i).1 = (U i).2 ∧
      ht (B (i + 1)) (U i).1 = (U i).2) ∧
      ∀ z ∈ P, ht z (U i).1 = (U i).2 → z = c ∨ z = A i ∨ z = B (i + 1))
    (hD : ∀ i ≤ k + 1, (ht d (D i).1 = (D i).2 ∧ ht (B i) (D i).1 = (D i).2 ∧
      ht (A (i + 1)) (D i).1 = (D i).2) ∧
      ∀ z ∈ P, ht z (D i).1 = (D i).2 → z = d ∨ z = B i ∨ z = A (i + 1))
    (AA : ∀ i ≤ k + 2, ∀ j ≤ k + 2, i ≠ j → A i ≠ A j)
    (BB : ∀ i ≤ k + 2, ∀ j ≤ k + 2, i ≠ j → B i ≠ B j)
    (AB : ∀ i ≤ k + 2, ∀ j ≤ k + 2, A i ≠ B j)
    (pA : ∀ i ≤ k + 2, A i ≠ p) (pB : ∀ i ≤ k + 2, B i ≠ p)
    (cA : ∀ i ≤ k + 2, c ≠ A i) (cB : ∀ i ≤ k + 2, c ≠ B i)
    (dA : ∀ i ≤ k + 2, d ≠ A i) (dB : ∀ i ≤ k + 2, d ≠ B i)
    (cp : c ≠ p) (dp : d ≠ p) (cd : c ≠ d)
    (f1 : f p = 0) (f2 : f c = 0) (f3 : f d = 0) (f4 : f (A k) = 0) (f5 : f (A (k + 1)) = 0)
    (f6 : f (B k) = 0) (f7 : f (B (k + 1)) = 0) (f8 : f (B (k + 2)) = 0) : f (A (k + 2)) = 0 := by
  have n1 : ∀ z ∈ P, z ≠ c → z ≠ A k → z ≠ B (k + 1) → lnf (U k) z ≠ 0 := fun z hz h1 h2 h3 h => by
    rcases (hU k (by omega)).2 z hz (lnf_eq_zero.1 h) with e | e | e
    exacts [h1 e, h2 e, h3 e]
  have n2 : ∀ z ∈ P, z ≠ d → z ≠ B k → z ≠ A (k + 1) → lnf (D k) z ≠ 0 := fun z hz h1 h2 h3 h => by
    rcases (hD k (by omega)).2 z hz (lnf_eq_zero.1 h) with e | e | e
    exacts [h1 e, h2 e, h3 e]
  refine hf.grid (x11 := A k) (x12 := B k) (x13 := p) (x21 := c) (x22 := A (k + 1))
    (x23 := B (k + 2)) (x31 := B (k + 1)) (x32 := d) (x33 := A (k + 2)) (R1 := v k)
    (R2 := U (k + 1)) (R3 := D (k + 1)) (C1 := U k) (C2 := D k) (C3 := v (k + 2))
    (lnf_eq_zero.2 (hv k (by omega)).2.1) (lnf_eq_zero.2 (hv k (by omega)).2.2)
    (lnf_eq_zero.2 (hv k (by omega)).1) (lnf_eq_zero.2 (hU (k + 1) (by omega)).1.1)
    (lnf_eq_zero.2 (hU (k + 1) (by omega)).1.2.1) (lnf_eq_zero.2 (hU (k + 1) (by omega)).1.2.2)
    (lnf_eq_zero.2 (hD (k + 1) (by omega)).1.2.1) (lnf_eq_zero.2 (hD (k + 1) (by omega)).1.1)
    (lnf_eq_zero.2 (hD (k + 1) (by omega)).1.2.2)
    (lnf_eq_zero.2 (hU k (by omega)).1.2.1) (lnf_eq_zero.2 (hU k (by omega)).1.1)
    (lnf_eq_zero.2 (hU k (by omega)).1.2.2) (lnf_eq_zero.2 (hD k (by omega)).1.2.1)
    (lnf_eq_zero.2 (hD k (by omega)).1.2.2) (lnf_eq_zero.2 (hD k (by omega)).1.1)
    (lnf_eq_zero.2 (hv (k + 2) (by omega)).1) (lnf_eq_zero.2 (hv (k + 2) (by omega)).2.2)
    (lnf_eq_zero.2 (hv (k + 2) (by omega)).2.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f4 f6 f1 f2 f5 f8 f7 f3
  · exact hP.ne (hA _ (by omega)) hc (cA _ (by omega)).symm
  · exact hP.ne (hA _ (by omega)) (hB _ (by omega)) (AB _ (by omega) _ (by omega))
  · exact hP.ne hc (hB _ (by omega)) (cB _ (by omega))
  · exact hP.ne (hB _ (by omega)) (hA _ (by omega)) (AB _ (by omega) _ (by omega)).symm
  · exact hP.ne (hB _ (by omega)) hd (dB _ (by omega)).symm
  · exact hP.ne (hA _ (by omega)) hd (dA _ (by omega)).symm
  · exact hP.ne hp (hB _ (by omega)) (pB _ (by omega)).symm
  · exact n1 _ (hB _ (by omega)) (cB _ (by omega)).symm (AB _ (by omega) _ (by omega)).symm
      (BB _ (by omega) _ (by omega) (by omega))
  · exact n1 _ (hA _ (by omega)) (cA _ (by omega)).symm (AA _ (by omega) _ (by omega) (by omega))
      (AB _ (by omega) _ (by omega))
  · exact n1 _ hd cd.symm (dA _ (by omega)) (dB _ (by omega))
  · exact n1 _ hp cp.symm (pA _ (by omega)).symm (pB _ (by omega)).symm
  · exact n1 _ (hB _ (by omega)) (cB _ (by omega)).symm (AB _ (by omega) _ (by omega)).symm
      (BB _ (by omega) _ (by omega) (by omega))
  · exact n2 _ hp dp.symm (pB _ (by omega)).symm (pA _ (by omega)).symm
  · exact n2 _ (hB _ (by omega)) (dB _ (by omega)).symm (BB _ (by omega) _ (by omega) (by omega))
      (AB _ (by omega) _ (by omega)).symm

/-- One step of the propagation of a cubic along a run, on the lines through `p`, `c`, `e`. -/
private theorem step_two {P : Finset Pt} (hP : Gen P) {f : Pt → ℝ} (hf : IsCub f) {k : ℕ}
    {p c e : Pt} {v U W A B : ℕ → Pt} (hp : p ∈ P) (hc : c ∈ P) (he : e ∈ P)
    (hA : ∀ i ≤ k + 3, A i ∈ P) (hB : ∀ i ≤ k + 3, B i ∈ P)
    (hv : ∀ i ≤ k + 3, (ht p (v i).1 = (v i).2 ∧ ht (A i) (v i).1 = (v i).2 ∧
      ht (B i) (v i).1 = (v i).2) ∧
      ∀ z ∈ P, ht z (v i).1 = (v i).2 → z = p ∨ z = A i ∨ z = B i)
    (hU : ∀ i ≤ k + 2, (ht c (U i).1 = (U i).2 ∧ ht (A i) (U i).1 = (U i).2 ∧
      ht (B (i + 1)) (U i).1 = (U i).2))
    (hW : ∀ i ≤ k + 1, (ht e (W i).1 = (W i).2 ∧ ht (A i) (W i).1 = (W i).2 ∧
      ht (B (i + 2)) (W i).1 = (W i).2) ∧
      ∀ z ∈ P, ht z (W i).1 = (W i).2 → z = e ∨ z = A i ∨ z = B (i + 2))
    (AA : ∀ i ≤ k + 3, ∀ j ≤ k + 3, i ≠ j → A i ≠ A j)
    (BB : ∀ i ≤ k + 3, ∀ j ≤ k + 3, i ≠ j → B i ≠ B j)
    (AB : ∀ i ≤ k + 3, ∀ j ≤ k + 3, A i ≠ B j)
    (pA : ∀ i ≤ k + 3, A i ≠ p) (pB : ∀ i ≤ k + 3, B i ≠ p)
    (cA : ∀ i ≤ k + 3, c ≠ A i) (cB : ∀ i ≤ k + 3, c ≠ B i)
    (eA : ∀ i ≤ k + 3, e ≠ A i) (eB : ∀ i ≤ k + 3, e ≠ B i)
    (cp : c ≠ p) (ep : e ≠ p) (ce : c ≠ e)
    (f1 : f p = 0) (f2 : f c = 0) (f3 : f e = 0) (f4 : f (A k) = 0) (f5 : f (A (k + 1)) = 0)
    (f6 : f (A (k + 2)) = 0) (f7 : f (B (k + 1)) = 0) (f8 : f (B (k + 2)) = 0) :
    f (B (k + 3)) = 0 := by
  have n1 : ∀ z ∈ P, z ≠ e → z ≠ A k → z ≠ B (k + 2) → lnf (W k) z ≠ 0 := fun z hz h1 h2 h3 h => by
    rcases (hW k (by omega)).2 z hz (lnf_eq_zero.1 h) with e | e | e
    exacts [h1 e, h2 e, h3 e]
  have n2 : ∀ z ∈ P, z ≠ p → z ≠ A (k + 1) → z ≠ B (k + 1) → lnf (v (k + 1)) z ≠ 0 :=
    fun z hz h1 h2 h3 h => by
    rcases (hv (k + 1) (by omega)).2 z hz (lnf_eq_zero.1 h) with e | e | e
    exacts [h1 e, h2 e, h3 e]
  refine hf.grid (x11 := A k) (x12 := B (k + 1)) (x13 := c) (x21 := B (k + 2)) (x22 := p)
    (x23 := A (k + 2)) (x31 := e) (x32 := A (k + 1)) (x33 := B (k + 3)) (R1 := U k)
    (R2 := v (k + 2)) (R3 := W (k + 1)) (C1 := W k) (C2 := v (k + 1)) (C3 := U (k + 2))
    (lnf_eq_zero.2 (hU k (by omega)).2.1) (lnf_eq_zero.2 (hU k (by omega)).2.2)
    (lnf_eq_zero.2 (hU k (by omega)).1) (lnf_eq_zero.2 (hv (k + 2) (by omega)).1.2.2)
    (lnf_eq_zero.2 (hv (k + 2) (by omega)).1.1) (lnf_eq_zero.2 (hv (k + 2) (by omega)).1.2.1)
    (lnf_eq_zero.2 (hW (k + 1) (by omega)).1.1) (lnf_eq_zero.2 (hW (k + 1) (by omega)).1.2.1)
    (lnf_eq_zero.2 (hW (k + 1) (by omega)).1.2.2)
    (lnf_eq_zero.2 (hW k (by omega)).1.2.1) (lnf_eq_zero.2 (hW k (by omega)).1.2.2)
    (lnf_eq_zero.2 (hW k (by omega)).1.1) (lnf_eq_zero.2 (hv (k + 1) (by omega)).1.2.2)
    (lnf_eq_zero.2 (hv (k + 1) (by omega)).1.1) (lnf_eq_zero.2 (hv (k + 1) (by omega)).1.2.1)
    (lnf_eq_zero.2 (hU (k + 2) (by omega)).1) (lnf_eq_zero.2 (hU (k + 2) (by omega)).2.1)
    (lnf_eq_zero.2 (hU (k + 2) (by omega)).2.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f4 f7 f2 f8 f1 f6 f3 f5
  · exact hP.ne (hA _ (by omega)) (hB _ (by omega)) (AB _ (by omega) _ (by omega))
  · exact hP.ne (hA _ (by omega)) he (eA _ (by omega)).symm
  · exact hP.ne (hB _ (by omega)) he (eB _ (by omega)).symm
  · exact hP.ne (hB _ (by omega)) hp (pB _ (by omega))
  · exact hP.ne (hB _ (by omega)) (hA _ (by omega)) (AB _ (by omega) _ (by omega)).symm
  · exact hP.ne hp (hA _ (by omega)) (pA _ (by omega)).symm
  · exact hP.ne hc (hA _ (by omega)) (cA _ (by omega))
  · exact n1 _ (hB _ (by omega)) (eB _ (by omega)).symm (AB _ (by omega) _ (by omega)).symm
      (BB _ (by omega) _ (by omega) (by omega))
  · exact n1 _ hp ep.symm (pA _ (by omega)).symm (pB _ (by omega)).symm
  · exact n1 _ (hA _ (by omega)) (eA _ (by omega)).symm (AA _ (by omega) _ (by omega) (by omega))
      (AB _ (by omega) _ (by omega))
  · exact n1 _ hc ce (cA _ (by omega)) (cB _ (by omega))
  · exact n1 _ (hA _ (by omega)) (eA _ (by omega)).symm (AA _ (by omega) _ (by omega) (by omega))
      (AB _ (by omega) _ (by omega))
  · exact n2 _ hc cp (cA _ (by omega)) (cB _ (by omega))
  · exact n2 _ (hA _ (by omega)) (pA _ (by omega)) (AA _ (by omega) _ (by omega) (by omega))
      (AB _ (by omega) _ (by omega))

private theorem Star.good {P : Finset Pt} {G : Pt → Pt → Pt → Prop} {z u w : Pt}
    (h : Star P G z u w) :
    G z u w := h.1

private theorem Row.edges {P : Finset Pt} (hP : Gen P) {T : ℕ} {p : Pt} {v A B U : ℕ → Pt}
    (h : Row P T p v A B U) (hg : ∀ i, i + 1 ≤ T → Good2 P p (v i) (v (i + 1))) {i : ℕ}
    (hi : i + 1 ≤ T) : Star P (Good P) (B (i + 1)) (v (i + 1)) (U i) :=
  (hg i hi).2.2 _ _ ⟨(h.hB _ hi).1, h.v_mem_verts hP hi, h.apex_mem_verts hP hi,
    h.v_ne_U hi hi, (h.side i hi).rw, (h.side i hi).rU, (h.side i hi).wU⟩

/-- The points on the vertices of a run of good edges lie on a cubic through `p`. -/
private theorem run_cubic {P : Finset Pt} (hP : Gen P) {p : Pt} {T : ℕ} {v : ℕ → Pt} (hT : 1 ≤ T)
    (hv : ∀ i, i + 1 ≤ T → (v i).1 < (v (i + 1)).1)
    (hg : ∀ i, i + 1 ≤ T → Good2 P p (v i) (v (i + 1))) :
    ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ cub c p = 0 ∧ ∀ i ≤ T, ∀ q ∈ ptsOn P (v i), cub c q = 0 := by
  obtain ⟨A, B, U, D, hR, hR', sU, sD⟩ := exists_rows hP hT hv fun i hi => (hg i hi).1.1
  have hl : ∀ {f : Pt → ℝ}, f p = 0 → (∀ i ≤ T, f (A i) = 0 ∧ f (B i) = 0) →
      ∀ i ≤ T, ∀ q ∈ ptsOn P (v i), f q = 0 := by
    intro f h1 h2 i hi q hq
    obtain ⟨hq, hq'⟩ := mem_ptsOn.1 hq
    rcases hR.lines i hi q hq hq' with rfl | rfl | rfl
    exacts [h1, (h2 i hi).1, (h2 i hi).2]
  rcases Nat.lt_or_ge T 4 with hT4 | hT4
  · obtain ⟨c, hc, h⟩ := exists_cub ![p, A 0, B 0, A 1, B 1, A 2, B 2, A 3, B 3]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    simp only [Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨c, hc, h0, hl h0 fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩]
  have E1 : ∀ i, i + 1 ≤ T → Star P (Good P) (B (i + 1)) (v (i + 1)) (U i) :=
    fun i hi => hR.edges hP hg hi
  have E2 : ∀ i, i + 1 ≤ T → Star P (Good P) (A (i + 1)) (v (i + 1)) (D i) :=
    fun i hi => hR'.edges hP hg hi
  obtain ⟨c, hc, hcp, c1, c2, c3⟩ := hR.next hP (by omega) fun i hi => (E1 i hi).1
  obtain ⟨d, hd, hdp, d1, -, -⟩ := hR'.next hP (by omega) fun i hi => (E2 i hi).1
  have uV : ∀ i, i + 1 ≤ T → U i ∈ verts P := fun i hi => hR.apex_mem_verts hP hi
  obtain ⟨W, hS⟩ := hR.second hP (by omega) hc hcp c1 c2 c3 fun i hi =>
    (E1 i (by omega)).2.2 c _ ⟨hc, uV i (by omega), uV (i + 1) hi,
      fun e => (c2 i hi).2 (congrArg Prod.fst e), (c1 i (by omega)).1, (c1 (i + 1) hi).1,
      (c2 i hi).1⟩
  obtain ⟨e, he, hec, e1, -, -⟩ := hS.next hP (by omega) fun i hi =>
    (E1 (i + 1) (by omega)).2.2 _ _ ⟨(hS.hB _ hi).1, hS.v_mem_verts hP hi, hS.apex_mem_verts hP hi,
      hS.v_ne_U hi hi, (hS.side i hi).rw, (hS.side i hi).rU, (hS.side i hi).wU⟩
  have mono : ∀ j, ∀ i < j, j ≤ T → (v i).1 < (v j).1 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi hj
      rcases Nat.lt_or_ge i j with h | h
      · exact (ih i h (by omega)).trans (hv j hj)
      · obtain rfl : i = j := by omega
        exact hv i hj
  have vne : ∀ i ≤ T, ∀ j ≤ T, i ≠ j → (v i).1 ≠ (v j).1 := fun i hi j hj hij => by
    rcases Nat.lt_or_ge i j with h | h
    · exact (mono j i h hj).ne
    · exact (mono i j (by omega) hi).ne'
  have AA : ∀ i ≤ T, ∀ j ≤ T, i ≠ j → A i ≠ A j := fun i hi j hj h =>
    hR.A_ne_A hP hi hj (vne i hi j hj h)
  have BB : ∀ i ≤ T, ∀ j ≤ T, i ≠ j → B i ≠ B j := fun i hi j hj h =>
    hR.B_ne_B hP hi hj (vne i hi j hj h)
  have AB : ∀ i ≤ T, ∀ j ≤ T, A i ≠ B j := fun i hi j hj => by
    rcases eq_or_ne i j with rfl | h
    · exact hR.AB i hi
    · exact hR.A_ne_B hP hi hj (vne i hi j hj h)
  have mA : ∀ i ≤ T, A i ∈ P := fun i hi => (hR.hA i hi).1
  have mB : ∀ i ≤ T, B i ∈ P := fun i hi => (hR.hB i hi).1
  have UD : ∀ i j, i + 1 ≤ T → j + 1 ≤ T → U i ≠ D j := fun i j hi hj h => by
    have h1 := sU i hi
    have h2 := sD j hj
    rw [h] at h1; exact lt_asymm h1 h2
  have WD : ∀ i j, i + 2 ≤ T → j + 1 ≤ T → W i ≠ D j := fun i j hi hj h => by
    have h1 := sU i (by omega)
    have h2 := sD j hj
    have h3 := (hS.side i (by omega)).uU p hR.hp
    rw [h] at h3
    exact absurd h3 (not_le.2 (mul_neg_of_neg_of_pos h1 h2))
  have WU : ∀ i j, i + 2 ≤ T → j + 1 ≤ T → W i ≠ U j := fun i j hi hj h =>
    (hS.side i (by omega)).side (by rw [h]; exact ev_eq_zero.2 (c1 j hj).1)
  have cA : ∀ i ≤ T, c ≠ A i := by
    intro i hi
    by_cases h : i + 1 ≤ T
    · exact (c1 i h).2.1
    · rintro rfl
      exact UD (T - 2) (T - 1) (by omega) (by omega) (meet hP hc (mB (T - 1) (by omega))
        (AB _ hi _ (by omega)) (c1 _ (by omega)).1 (by
          simpa [show T - 2 + 1 = T - 1 by omega] using (hR.side (T - 2) (by omega)).rU) (by
          simpa [show T - 1 + 1 = i by omega] using (hR'.side (T - 1) (by omega)).rU)
          (hR'.side (T - 1) (by omega)).qU)
  have cB : ∀ i ≤ T, c ≠ B i := by
    intro i hi
    rcases i with _ | i
    · rintro rfl
      exact UD 1 0 (by omega) (by omega) (meet hP hc (mA 1 (by omega)) (AB 1 (by omega) 0 hi).symm
        (c1 1 (by omega)).1 (hR.side 1 (by omega)).qU (hR'.side 0 (by omega)).qU
        (hR'.side 0 (by omega)).rU)
    · exact (c1 i hi).2.2.1
  have dB : ∀ i ≤ T, d ≠ B i := by
    intro i hi
    by_cases h : i + 1 ≤ T
    · exact (d1 i h).2.1
    · rintro rfl
      exact UD (T - 1) (T - 2) (by omega) (by omega) (meet hP hd (mA (T - 1) (by omega))
        (AB _ (by omega) _ hi).symm (by
          simpa [show T - 1 + 1 = i by omega] using (hR.side (T - 1) (by omega)).rU)
          (hR.side (T - 1) (by omega)).qU (d1 _ (by omega)).1 (by
          simpa [show T - 2 + 1 = T - 1 by omega] using (hR'.side (T - 2) (by omega)).rU))
  have dA : ∀ i ≤ T, d ≠ A i := by
    intro i hi
    rcases i with _ | i
    · rintro rfl
      exact UD 0 1 (by omega) (by omega) (meet hP hd (mB 1 (by omega)) (AB 0 hi 1 (by omega))
        (hR.side 0 (by omega)).qU (hR.side 0 (by omega)).rU (d1 1 (by omega)).1
        (hR'.side 1 (by omega)).qU)
    · exact (d1 i hi).2.2.1
  have eA : ∀ i ≤ T, e ≠ A i := by
    intro i hi
    by_cases h : i + 2 ≤ T
    · exact (e1 i (by omega)).2.1
    · by_cases h' : i + 1 ≤ T
      · rintro rfl
        exact WU (T - 2) (T - 1) (by omega) (by omega) (meet hP he (mB T le_rfl)
          (AB _ hi _ le_rfl) (e1 _ (by omega)).1 (by
            simpa [show T - 2 + 1 + 1 = T by omega] using (hS.side (T - 2) (by omega)).rU) (by
            simpa [show T - 1 = i by omega] using (hR.side (T - 1) (by omega)).qU) (by
            simpa [show T - 1 + 1 = T by omega] using (hR.side (T - 1) (by omega)).rU))
      · rintro rfl
        exact WD (T - 3) (T - 1) (by omega) (by omega) (meet hP he (mB (T - 1) (by omega))
          (AB _ hi _ (by omega)) (e1 _ (by omega)).1 (by
            simpa [show T - 3 + 1 + 1 = T - 1 by omega] using (hS.side (T - 3) (by omega)).rU) (by
            simpa [show T - 1 + 1 = i by omega] using (hR'.side (T - 1) (by omega)).rU)
            (hR'.side (T - 1) (by omega)).qU)
  have eB : ∀ i ≤ T, e ≠ B i := by
    intro i hi
    rcases i with _ | _ | i
    · rintro rfl
      exact WD 1 0 (by omega) (by omega) (meet hP he (mA 1 (by omega)) (AB 1 (by omega) 0 hi).symm
        (e1 1 (by omega)).1 (hS.side 1 (by omega)).qU (hR'.side 0 (by omega)).qU
        (hR'.side 0 (by omega)).rU)
    · rintro rfl
      exact WU 0 0 (by omega) (by omega) (meet hP he (mA 0 (by omega)) (AB 0 (by omega) 1 hi).symm
        (e1 0 (by omega)).1 (hS.side 0 (by omega)).qU (hR.side 0 (by omega)).rU
        (hR.side 0 (by omega)).qU)
    · exact (e1 i (by omega)).2.2.1
  have cd : c ≠ d := by
    rintro rfl
    exact UD 1 0 (by omega) (by omega) (meet hP hc (mA 1 (by omega)) (cA 1 (by omega))
      (c1 1 (by omega)).1 (hR.side 1 (by omega)).qU (d1 0 (by omega)).1 (hR'.side 0 (by omega)).rU)
  have ep : e ≠ p := by
    rintro rfl
    have h0 : W 0 = v 0 := meet hP he (mA 0 (by omega)) (eA 0 (by omega)) (e1 0 (by omega)).1
      (hS.side 0 (by omega)).qU (hR.pv 0 (by omega)) (hR.hA 0 (by omega)).2.2
    have h1 := (hS.side 0 (by omega)).rU
    rw [h0] at h1
    rcases hR.lines 0 (by omega) _ (mB 2 (by omega)) h1 with h | h | h
    · exact (hR.hB 2 (by omega)).2.1 h
    · exact AB 0 (by omega) 2 (by omega) h.symm
    · exact BB 2 (by omega) 0 (by omega) (by omega) h
  obtain ⟨F, hF, h⟩ := exists_cub ![p, A 0, B 0, A 1, B 1, A 2, c, d, e]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  simp only [Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hf : IsCub (cub F) := ⟨F, fun _ => rfl⟩
  have vA : ∀ i ≤ T, ht p (v i).1 = (v i).2 ∧ ht (A i) (v i).1 = (v i).2 ∧
      ht (B i) (v i).1 = (v i).2 := fun i hi => ⟨hR.pv i hi, (hR.hA i hi).2.2, (hR.hB i hi).2.2⟩
  have hUc : ∀ i, i + 1 ≤ T → (ht c (U i).1 = (U i).2 ∧ ht (A i) (U i).1 = (U i).2 ∧
      ht (B (i + 1)) (U i).1 = (U i).2) ∧
      ∀ z ∈ P, ht z (U i).1 = (U i).2 → z = c ∨ z = A i ∨ z = B (i + 1) := fun i hi =>
    ⟨⟨(c1 i hi).1, (hR.side i hi).qU, (hR.side i hi).rU⟩, (c1 i hi).2.2.2⟩
  have hDc : ∀ i, i + 1 ≤ T → (ht d (D i).1 = (D i).2 ∧ ht (B i) (D i).1 = (D i).2 ∧
      ht (A (i + 1)) (D i).1 = (D i).2) ∧
      ∀ z ∈ P, ht z (D i).1 = (D i).2 → z = d ∨ z = B i ∨ z = A (i + 1) := fun i hi =>
    ⟨⟨(d1 i hi).1, (hR'.side i hi).qU, (hR'.side i hi).rU⟩, (d1 i hi).2.2.2⟩
  have hWc : ∀ i, i + 2 ≤ T → (ht e (W i).1 = (W i).2 ∧ ht (A i) (W i).1 = (W i).2 ∧
      ht (B (i + 2)) (W i).1 = (W i).2) ∧
      ∀ z ∈ P, ht z (W i).1 = (W i).2 → z = e ∨ z = A i ∨ z = B (i + 2) := fun i hi =>
    ⟨⟨(e1 i (by omega)).1, (hS.side i (by omega)).qU, (hS.side i (by omega)).rU⟩,
      (e1 i (by omega)).2.2.2⟩
  have pA : ∀ i ≤ T, A i ≠ p := fun i hi => (hR.hA i hi).2.1
  have pB : ∀ i ≤ T, B i ≠ p := fun i hi => (hR.hB i hi).2.1
  have hB2 : cub F (B 2) = 0 := by
    refine step_one hP hf (k := 0) (p := p) (c := d) (d := c) (v := v) (U := D) (D := U) (A := B)
      (B := A) hR.hp hd hc (fun i hi => mB i (by omega)) (fun i hi => mA i (by omega))
      (fun i hi => ⟨(vA i (by omega)).1, (vA i (by omega)).2.2, (vA i (by omega)).2.1⟩)
      (fun i hi => hDc i (by omega)) (fun i hi => hUc i (by omega))
      (fun i hi j hj => BB i (by omega) j (by omega))
      (fun i hi j hj => AA i (by omega) j (by omega))
      (fun i hi j hj => (AB j (by omega) i (by omega)).symm)
      (fun i hi => pB i (by omega)) (fun i hi => pA i (by omega))
      (fun i hi => dB i (by omega)) (fun i hi => dA i (by omega)) (fun i hi => cB i (by omega))
      (fun i hi => cA i (by omega)) hdp hcp cd.symm h0 h7 h6 h2 h4 h1 h3 h5
  have main : ∀ k, k + 2 ≤ T → ∀ i ≤ k + 2, cub F (A i) = 0 ∧ cub F (B i) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, hB2⟩]
    | succ k ih =>
      intro hk i hi
      have ih := ih (by omega)
      have hb : cub F (B (k + 3)) = 0 :=
        step_two hP hf (k := k) (p := p) (c := c) (e := e) (v := v) (U := U) (W := W) (A := A)
          (B := B) hR.hp hc he (fun i hi => mA i (by omega)) (fun i hi => mB i (by omega))
          (fun i hi => ⟨vA i (by omega), hR.lines i (by omega)⟩)
          (fun i hi => (hUc i (by omega)).1) (fun i hi => hWc i (by omega))
          (fun i hi j hj => AA i (by omega) j (by omega))
          (fun i hi j hj => BB i (by omega) j (by omega))
          (fun i hi j hj => AB i (by omega) j (by omega))
          (fun i hi => pA i (by omega)) (fun i hi => pB i (by omega))
          (fun i hi => cA i (by omega)) (fun i hi => cB i (by omega)) (fun i hi => eA i (by omega))
          (fun i hi => eB i (by omega)) hcp ep hec.symm h0 h6 h8 (ih k (by omega)).1
          (ih (k + 1) (by omega)).1 (ih (k + 2) (by omega)).1 (ih (k + 1) (by omega)).2
          (ih (k + 2) (by omega)).2
      have ha : cub F (A (k + 3)) = 0 :=
        step_one hP hf (k := k + 1) (p := p) (c := c) (d := d) (v := v) (U := U) (D := D) (A := A)
          (B := B) hR.hp hc hd (fun i hi => mA i (by omega)) (fun i hi => mB i (by omega))
          (fun i hi => vA i (by omega))
          (fun i hi => hUc i (by omega)) (fun i hi => hDc i (by omega))
          (fun i hi j hj => AA i (by omega) j (by omega))
          (fun i hi j hj => BB i (by omega) j (by omega))
          (fun i hi j hj => AB i (by omega) j (by omega))
          (fun i hi => pA i (by omega)) (fun i hi => pB i (by omega))
          (fun i hi => cA i (by omega)) (fun i hi => cB i (by omega)) (fun i hi => dA i (by omega))
          (fun i hi => dB i (by omega)) hcp hdp cd h0 h6 h7 (ih (k + 1) (by omega)).1
          (ih (k + 2) (by omega)).1 (ih (k + 1) (by omega)).2 (ih (k + 2) (by omega)).2 hb
      rcases Nat.lt_or_ge i (k + 3) with h | h
      · exact ih i (by omega)
      · obtain rfl : i = k + 3 := by omega
        exact ⟨ha, hb⟩
  exact ⟨F, hF, h0, hl h0 fun i hi => main (T - 2) (by omega) i (by omega)⟩

/-!
## Point sets with few ordinary lines are covered by few cubics through each point
-/

/-- The vertices `v` on the line dual to `p` split into at most `k` classes; each class is a single
vertex, or consists of triple points all of whose lines pass, dually, to points of one cubic
through `p`. -/
private def Covered (P : Finset Pt) (p : Pt) (k : ℕ) : Prop :=
  ∃ lab : Pt → ℕ, (∀ v ∈ verts P, ht p v.1 = v.2 → lab v < k) ∧
    ∀ i, (∀ v ∈ verts P, ht p v.1 = v.2 → lab v = i → ∀ w ∈ verts P, ht p w.1 = w.2 → lab w = i →
        v = w) ∨
      ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ cub c p = 0 ∧ ∀ v ∈ verts P, ht p v.1 = v.2 → lab v = i →
        (ptsOn P v).card = 3 ∧ ∀ q ∈ ptsOn P v, cub c q = 0

private theorem covered {P : Finset Pt} (hP : Gen P) {p : Pt} (hp : p ∈ P) {Z : Finset ℝ}
    (hZ : ∀ a ∈ xs P p, a ∉ Z → ∃ b ∈ xs P p, Nxt P p a b ∧ Good2 P p (vt p a) (vt p b)) :
    Covered P p (Z.card + 1) := by
  classical
  have hmono : ∀ a b : ℝ, a ≤ b → (Z.filter (· < a)).card ≤ (Z.filter (· < b)).card :=
    fun a b h => Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le h⟩
  refine ⟨fun v => (Z.filter (· < v.1)).card, fun v _ _ => Nat.lt_succ_of_le
    (Finset.card_le_card (Finset.filter_subset _ _)), fun i => ?_⟩
  set X := (xs P p).filter fun a => (Z.filter (· < a)).card = i with hX
  have hvX : ∀ v ∈ verts P, ht p v.1 = v.2 → (Z.filter (· < v.1)).card = i → v.1 ∈ X :=
    fun v hv h h' => Finset.mem_filter.2 ⟨mem_xs_of_verts hP hp hv h, h'⟩
  rcases Nat.lt_or_ge X.card 2 with hc | hc
  · left
    intro v hv h1 h2 w hw h3 h4
    have := Finset.card_le_one.1 (Nat.le_of_lt_succ hc) _ (hvX v hv h1 h2) _ (hvX w hw h3 h4)
    exact Prod.ext this (by rw [← h1, ← h3, this])
  · right
    set e := X.orderEmbOfFin rfl with he
    have heX : ∀ m, e m ∈ X := fun m => Finset.orderEmbOfFin_mem X rfl m
    have hsur : ∀ x ∈ X, ∃ m, e m = x := fun x hx => by
      have := Finset.range_orderEmbOfFin X rfl
      have hx' : x ∈ Set.range (X.orderEmbOfFin rfl) := by rw [this]; exact Finset.mem_coe.2 hx
      exact hx'
    set a : ℕ → ℝ := fun j => if h : j < X.card then e ⟨j, h⟩ else 0 with ha
    have ha' : ∀ j (h : j < X.card), a j = e ⟨j, h⟩ := fun j h => by simp [ha, h]
    have hlt : ∀ j, j + 1 ≤ X.card - 1 → a j < a (j + 1) := fun j hj => by
      rw [ha' j (by omega), ha' (j + 1) (by omega)]
      exact e.strictMono (by simp [Fin.lt_def])
    have hg : ∀ j, j + 1 ≤ X.card - 1 → Good2 P p (vt p (a j)) (vt p (a (j + 1))) := by
      intro j hj
      have m1 : a j ∈ X := by rw [ha' j (by omega)]; exact heX _
      have m2 : a (j + 1) ∈ X := by rw [ha' (j + 1) (by omega)]; exact heX _
      obtain ⟨x1, y1⟩ := Finset.mem_filter.1 m1
      obtain ⟨x2, y2⟩ := Finset.mem_filter.1 m2
      have hnZ : a j ∉ Z := fun h => by
        have : (Z.filter (· < a j)).card < (Z.filter (· < a (j + 1))).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2
            ⟨a j, by simp [h, hlt j hj], by simp⟩)
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans (hlt j hj)⟩
        omega
      obtain ⟨b, hb, hn, h2⟩ := hZ _ x1 hnZ
      have hb1 : b ≤ a (j + 1) := by
        by_contra hc
        exact hn.2 _ x2 ⟨hlt j hj, not_le.1 hc⟩
      have hbX : b ∈ X := Finset.mem_filter.2 ⟨hb, le_antisymm
        ((hmono _ _ hb1).trans_eq y2) (y1.symm.trans_le (hmono _ _ hn.1.le))⟩
      obtain ⟨m, rfl⟩ := hsur b hbX
      have l1 := hn.1
      rw [ha' j (by omega), e.lt_iff_lt, Fin.lt_def] at l1
      rw [ha' (j + 1) (by omega), e.le_iff_le, Fin.le_def] at hb1
      simp only at l1 hb1
      have : m = ⟨j + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [ha' (j + 1) (by omega), ← this]
      exact h2
    obtain ⟨c, hc0, hcp, h⟩ := run_cubic hP (p := p) (T := X.card - 1) (v := fun j => vt p (a j))
      (by omega) hlt hg
    refine ⟨c, hc0, hcp, fun v hv h1 h2 => ?_⟩
    obtain ⟨m, hm⟩ := hsur _ (hvX v hv h1 h2)
    have hvm : vt p (a m) = v := by
      rw [ha' m m.2, hm]; exact Prod.ext rfl h1
    refine ⟨?_, by rw [← hvm]; exact h m (by have := m.2; omega)⟩
    by_cases h' : (m : ℕ) + 1 ≤ X.card - 1
    · rw [← hvm]; exact (hg m h').1.1.2.2.2.2.1
    · have hm2 := m.2
      have := (hg (m - 1) (by omega)).1.1.2.2.2.2.2.1
      rwa [show (m : ℕ) - 1 + 1 = m by omega, hvm] at this

open Classical in
/-- A set with at most as many ordinary lines as points has few lines with at least four points,
and is covered by few cubics through most of its points. -/
private theorem cover {P : Finset Pt} (hP : Gen P) (h2 : (ordl P).card ≤ P.card) :
    ((verts P).filter fun v => 4 ≤ (ptsOn P v).card).card ≤ 4 * P.card ∧
      ∃ k : Pt → ℕ, ∑ p ∈ P, k p ≤ 6085 * P.card ∧ ∀ p ∈ P, 1 ≤ k p ∧ Covered P p (k p) := by
  constructor
  · have h := card_bad_sides' hP h2
    have h1 : 4 * ((verts P).filter fun v => 4 ≤ (ptsOn P v).card).card ≤
        ∑ v ∈ (verts P).filter (fun v => 4 ≤ (ptsOn P v).card), (ptsOn P v).card := by
      rw [mul_comm, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => (Finset.mem_filter.1 hv).2
    omega
  · set Z : Pt → Finset ℝ := fun p =>
      (xs P p).filter fun a => (⟨p, a⟩ : Σ _ : Pt, ℝ) ∈ bad P (Good2 P) with hZ
    refine ⟨fun p => (Z p).card + 1, ?_, fun p hp =>
      ⟨Nat.le_add_left 1 _, covered hP hp fun a ha hn => ?_⟩⟩
    · have h1 : ∑ p ∈ P, (Z p).card ≤ (bad P (Good2 P)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card fun i hi => ?_
        exact (Finset.mem_filter.1 (Finset.mem_sigma.1 hi).2).2
      have h3 := card_bad_good2 hP h2
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    · by_contra hc
      exact hn (Finset.mem_filter.2 ⟨ha, Finset.mem_filter.2 ⟨mem_inc.2 ⟨hp, ha⟩, hc⟩⟩)

/-!
## Two cubics with many common points
-/

section
open Polynomial Polynomial.Bivariate

private theorem natDegree_det_le {n d : ℕ} (M : Matrix (Fin n) (Fin n) ℝ[X])
    (h : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => h (σ i) i).trans ?_
  simp

private theorem natDegree_resultant_le {f g : ℝ[X][Y]} {m n d : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ d)
    (hg : ∀ i, (g.coeff i).natDegree ≤ d) : (resultant f g m n).natDegree ≤ (m + n) * d := by
  refine natDegree_det_le _ fun i j => ?_
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · rw [Fin.addCases_left]; split_ifs
    · exact hg _
    · simp
  · rw [Fin.addCases_right]; split_ifs
    · exact hf _
    · simp

/-- Two coprime bivariate polynomials have few common zeros with distinct abscissas. -/
private theorem card_le_of_not_dvd {f g : ℝ[X][Y]} (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (df : ∀ i, (f.coeff i).natDegree ≤ 3) (dg : ∀ i, (g.coeff i).natDegree ≤ 3)
    (hf3 : f.natDegree ≤ 3) (hg3 : g.natDegree ≤ 3) {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt))
    (h : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) : S.card ≤ 18 := by
  classical
  obtain ⟨R, hR0, hRd, hR⟩ : ∃ R : ℝ[X], R ≠ 0 ∧ R.natDegree ≤ 18 ∧ ∀ p ∈ S, R.eval p.1 = 0 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · refine ⟨f.coeff 0, fun h1 => ?_, (df 0).trans (by norm_num), fun p hp => ?_⟩
      · rw [eq_C_of_natDegree_eq_zero h0, h1, C_0] at hf
        exact hf.ne_zero rfl
      · have h1 := (h p hp).1
        rw [eq_C_of_natDegree_eq_zero h0] at h1
        simpa [evalEval_C] using h1
    · refine ⟨resultant f g, ?_, (natDegree_resultant_le df dg).trans (by omega), fun p hp => ?_⟩
      · let K := FractionRing ℝ[X]
        have hprim : f.IsPrimitive := hf.isPrimitive h0.ne'
        have hirr : Irreducible (f.map (algebraMap ℝ[X] K)) :=
          (hprim.irreducible_iff_irreducible_map_fraction_map).1 hf
        have hinj : Function.Injective (algebraMap ℝ[X] K) := IsFractionRing.injective _ _
        have hnd : ¬ f.map (algebraMap ℝ[X] K) ∣ g.map (algebraMap ℝ[X] K) := by
          exact fun hd => hfg (hprim.dvd_of_fraction_map_dvd_fraction_map hd)
        have hcop := (hirr.coprime_iff_not_dvd).2 hnd
        have := resultant_ne_zero _ _ hcop
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
          resultant_map_map] at this
        exact fun h => this (by rw [h, map_zero])
      · obtain ⟨u, v, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
          (Or.inl h0.ne')
        have := congrArg (evalEval p.1 p.2) e
        rw [evalEval_add, evalEval_mul, evalEval_mul, (h p hp).1, (h p hp).2, evalEval_C] at this
        simpa using this.symm
  have h1 : (S.image Prod.fst).card ≤ R.roots.toFinset.card :=
    Finset.card_le_card fun x hx => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      rw [Multiset.mem_toFinset, mem_roots hR0]
      exact hR p hp
  rw [Finset.card_image_of_injOn hS] at h1
  exact h1.trans ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRd))

/-- The bivariate polynomial with the values `cub c`. -/
private noncomputable def biv (c : Fin 10 → ℝ) : ℝ[X][Y] :=
  C (C (c 0) + C (c 1) * X + C (c 3) * X ^ 2 + C (c 6) * X ^ 3) +
    C (C (c 2) + C (c 4) * X + C (c 7) * X ^ 2) * Y + C (C (c 5) + C (c 8) * X) * Y ^ 2 +
    C (C (c 9)) * Y ^ 3

private theorem evalEval_biv (c : Fin 10 → ℝ) (p : Pt) : (biv c).evalEval p.1 p.2 = cub c p := by
  simp only [biv, evalEval, eval_add, eval_mul, eval_C, eval_pow, eval_X, cub]; ring

private theorem coeff_aux {a₀ a₁ a₂ a₃ : ℝ[X]} (h₀ : a₀.natDegree ≤ 3) (h₁ : a₁.natDegree ≤ 3)
    (h₂ : a₂.natDegree ≤ 3) (h₃ : a₃.natDegree ≤ 3) (i : ℕ) :
    ((C a₀ + C a₁ * Y + C a₂ * Y ^ 2 + C a₃ * Y ^ 3 : ℝ[X][Y]).coeff i).natDegree ≤ 3 := by
  simp only [coeff_add, coeff_C_mul]
  rcases i with _ | _ | _ | _ | i <;> simp [coeff_C, coeff_X, coeff_X_pow, *]

private theorem coeff_biv (c : Fin 10 → ℝ) (i : ℕ) : ((biv c).coeff i).natDegree ≤ 3 :=
  coeff_aux (by compute_degree!) (by compute_degree!) (by compute_degree!) (by compute_degree!) i

private theorem natDegree_biv (c : Fin 10 → ℝ) : (biv c).natDegree ≤ 3 := by
  unfold biv; compute_degree

/-- The polynomial in two variables with the values `cub c`. -/
private noncomputable def mv (c : Fin 10 → ℝ) : MvPolynomial (Fin 2) ℝ
    := equivMvPolynomial ℝ (biv c)

private theorem eval_mv (c : Fin 10 → ℝ) (p : Pt) : MvPolynomial.eval ![p.1, p.2]
    (mv c) = cub c p := by
  simp only [mv, biv, map_add, map_mul, map_pow, equivMvPolynomial_C_C, equivMvPolynomial_C_X,
    equivMvPolynomial_X, MvPolynomial.eval_C, MvPolynomial.eval_X, cub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem totalDegree_mv (c : Fin 10 → ℝ) : (mv c).totalDegree ≤ 3 := by
  simp only [mv, biv, map_add, map_mul, map_pow, equivMvPolynomial_C_C, equivMvPolynomial_C_X,
    equivMvPolynomial_X]
  have hC : ∀ a : ℝ, (MvPolynomial.C a : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 0 := fun a => by simp
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun i => by simp
  have hp : ∀ (i : Fin 2) (n : ℕ),
      ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree ≤ n := fun i n => by simp
  have ha : ∀ {f g : MvPolynomial (Fin 2) ℝ} {n : ℕ}, f.totalDegree ≤ n → g.totalDegree ≤ n →
      (f + g).totalDegree ≤ n := fun h1 h2 =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
  have hm : ∀ {f g : MvPolynomial (Fin 2) ℝ} (a b n : ℕ), f.totalDegree ≤ a → g.totalDegree ≤ b →
      a + b ≤ n → (f * g).totalDegree ≤ n := fun a b n h1 h2 h3 =>
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine ha (ha (ha (ha (ha (ha ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact (hC _).trans (by norm_num)
  · exact hm 0 1 3 (hC _) (hX _) (by norm_num)
  · exact hm 0 2 3 (hC _) (hp _ _) (by norm_num)
  · exact hm 0 3 3 (hC _) (hp _ _) (by norm_num)
  · refine hm 2 1 3 (ha (ha ?_ ?_) ?_) (hX _) (by norm_num)
    · exact (hC _).trans (by norm_num)
    · exact hm 0 1 2 (hC _) (hX _) (by norm_num)
    · exact hm 0 2 2 (hC _) (hp _ _) (by norm_num)
  · refine hm 1 2 3 (ha ?_ ?_) (hp _ _) (by norm_num)
    · exact (hC _).trans (by norm_num)
    · exact hm 0 1 1 (hC _) (hX _) (by norm_num)
  · exact hm 0 3 3 (hC _) (hp _ _) (by norm_num)

private theorem IsQuad.add {f g : Pt → ℝ} (hf : IsQuad f) (hg : IsQuad g) :
    IsQuad fun p => f p + g p := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun i => c i + d i, fun p => by simp only [hc, hd, quad]; ring⟩

private theorem isQuad_monomial (a : ℝ) {i j : ℕ} (h : i + j ≤ 2) :
    IsQuad fun p => a * (p.1 ^ i * p.2 ^ j) := by
  have : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨![a, 0, 0, 0, 0, 0], fun p => by simp [quad]⟩
  · exact ⟨![0, a, 0, 0, 0, 0], fun p => by simp [quad]⟩
  · exact ⟨![0, 0, a, 0, 0, 0], fun p => by simp [quad]⟩
  · exact ⟨![0, 0, 0, a, 0, 0], fun p => by simp [quad]⟩
  · exact ⟨![0, 0, 0, 0, a, 0], fun p => by simp [quad]⟩
  · exact ⟨![0, 0, 0, 0, 0, a], fun p => by simp [quad]⟩

private theorem exists_quad {G : MvPolynomial (Fin 2) ℝ} (hG : G.totalDegree ≤ 2) (hG0 : G ≠ 0) :
    ∃ q : Fin 6 → ℝ, q ≠ 0 ∧ ∀ p : Pt, MvPolynomial.eval ![p.1, p.2] G = quad q p := by
  classical
  have key : ∀ s ⊆ G.support, IsQuad fun p : Pt =>
      ∑ d ∈ s, G.coeff d * ∏ i, (![p.1, p.2] : Fin 2 → ℝ) i ^ d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fun p => by simp [quad]⟩
    | insert d s hd ih =>
      intro hs
      simp only [Finset.sum_insert hd]
      refine IsQuad.add ?_ (ih ((Finset.subset_insert d s).trans hs))
      have h1 := MvPolynomial.le_totalDegree (hs (Finset.mem_insert_self d s))
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine isQuad_monomial _ ?_
      rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at h1
      exact h1.trans hG
  obtain ⟨q, hq⟩ := key _ subset_rfl
  have hq' : ∀ p : Pt, MvPolynomial.eval ![p.1, p.2] G = quad q p := fun p => by
    rw [MvPolynomial.eval_eq', ← hq]
  refine ⟨q, fun h => hG0 (MvPolynomial.funext fun x => ?_), hq'⟩
  have := hq' (x 0, x 1)
  have hx : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext i; fin_cases i <;> rfl
  rw [h] at this
  simp only [hx] at this
  rw [this]; simp [quad]

private theorem cub_eq_zero {c : Fin 10 → ℝ} (e : ∀ p, cub c p = 0) : c = 0 := by
  have e1 := e (0, 0)
  have e2 := e (1, 0)
  have e3 := e (-1, 0)
  have e4 := e (2, 0)
  have e5 := e (0, 1)
  have e6 := e (0, -1)
  have e7 := e (0, 2)
  have e8 := e (1, 1)
  have e9 := e (1, -1)
  have e10 := e (-1, 1)
  simp only [cub] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  ext i
  fin_cases i <;> simp only [Pi.zero_apply] <;> simp <;> linarith

private theorem quad_eq_zero {c : Fin 6 → ℝ} (e : ∀ p, quad c p = 0) : c = 0 := by
  have e1 := e (0, 0)
  have e2 := e (1, 0)
  have e3 := e (-1, 0)
  have e5 := e (0, 1)
  have e6 := e (0, -1)
  have e8 := e (1, 1)
  simp only [quad] at e1 e2 e3 e5 e6 e8
  norm_num at e1 e2 e3 e5 e6 e8
  ext i
  fin_cases i <;> simp only [Pi.zero_apply] <;> simp <;> linarith

/-- The zero set of the cubic `c` is contained in the union of two curves of degree at most two. -/
private def Reducible (c : Fin 10 → ℝ) : Prop :=
  ∃ q₁ q₂ : Fin 6 → ℝ, q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ ∀ p, cub c p = 0 → quad q₁ p = 0 ∨ quad q₂ p = 0

/-- Two cubics with at least 19 common points with distinct abscissas are proportional or the
first one is reducible. -/
private theorem bezout {c d : Fin 10 → ℝ} (hc : c ≠ 0) {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt)) (h : ∀ p ∈ S, cub c p = 0 ∧ cub d p = 0)
    (hcard : 19 ≤ S.card) : (∃ t : ℝ, ∀ p, cub d p = t * cub c p) ∨ Reducible c := by
  by_cases hr : Reducible c
  · exact Or.inr hr
  left
  have hF0 : mv c ≠ 0 := by
    intro h0
    exact hc (cub_eq_zero fun p => by rw [← eval_mv, h0, map_zero])
  have hd : 2 < (mv c).totalDegree := by
    by_contra hle
    obtain ⟨q, hq0, hq⟩ := exists_quad (not_lt.1 hle) hF0
    exact hr ⟨q, q, hq0, hq0, fun p hp => Or.inl (by rw [← hq, eval_mv, hp])⟩
  have hd3 := totalDegree_mv c
  have hnu : ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → ¬ IsUnit G → 1 ≤ G.totalDegree := by
    intro G hG0 hGu
    by_contra hlt
    have h0 : G.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    refine hGu ?_
    rw [h0]
    refine IsUnit.map _ (IsUnit.mk0 _ fun h1 => hG0 ?_)
    rw [h0, h1, map_zero]
  have hirr : Irreducible (mv c) := by
    refine ⟨fun hu => ?_, fun G H hGH => ?_⟩
    · obtain ⟨u, hu⟩ := hu
      have := MvPolynomial.totalDegree_mul_of_isDomain (f := (u : MvPolynomial (Fin 2) ℝ))
        (g := ↑u⁻¹) u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv, MvPolynomial.totalDegree_one, hu] at this
      omega
    · by_contra hcon
      push Not at hcon
      have hG0 : G ≠ 0 := fun h => hF0 (by rw [hGH, h, zero_mul])
      have hH0 : H ≠ 0 := fun h => hF0 (by rw [hGH, h, mul_zero])
      have h1 := hnu G hG0 hcon.1
      have h2 := hnu H hH0 hcon.2
      have h3 := MvPolynomial.totalDegree_mul_of_isDomain hG0 hH0
      rw [← hGH] at h3
      obtain ⟨q₁, q1, e1⟩ := exists_quad (G := G) (by omega) hG0
      obtain ⟨q₂, q2, e2⟩ := exists_quad (G := H) (by omega) hH0
      refine hr ⟨q₁, q₂, q1, q2, fun p hp => ?_⟩
      rw [← eval_mv, hGH, map_mul, e1, e2] at hp
      exact mul_eq_zero.1 hp
  by_cases hdvd : mv c ∣ mv d
  · obtain ⟨G, hG⟩ := hdvd
    by_cases hd0 : mv d = 0
    · exact ⟨0, fun p => by rw [← eval_mv, hd0, map_zero, zero_mul]⟩
    have hG0 : G ≠ 0 := fun h => hd0 (by rw [hG, h, mul_zero])
    have h3 := MvPolynomial.totalDegree_mul_of_isDomain hF0 hG0
    rw [← hG] at h3
    have h4 := totalDegree_mv d
    have h5 : G.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h5
    refine ⟨G.coeff 0, fun p => ?_⟩
    rw [← eval_mv, ← eval_mv, hG, map_mul, h5, MvPolynomial.eval_C, mul_comm]
    simp
  · exfalso
    have e1 : Irreducible (biv c) :=
      (MulEquiv.irreducible_iff (equivMvPolynomial ℝ)).1 hirr
    have e2 : ¬ biv c ∣ biv d := fun h => hdvd (map_dvd (equivMvPolynomial ℝ) h)
    have := card_le_of_not_dvd e1 e2 (coeff_biv c) (coeff_biv d) (natDegree_biv c) (natDegree_biv d)
      hS fun p hp => by rw [evalEval_biv, evalEval_biv]; exact h p hp
    omega

end

/-!
## Conics and the cubics through many of their points
-/

private theorem Gen.subset {A P : Finset Pt} (h : Gen P) (hA : A ⊆ P) : Gen A :=
  Set.InjOn.mono (by exact_mod_cast hA) h

private theorem lnf_ln_left (p q : Pt) : lnf (ln p q) p = 0 := lnf_eq_zero.2 (ht_ln_left p q)

private theorem lnf_ln_right {p q : Pt} (h : p.1 ≠ q.1) : lnf (ln p q) q = 0 :=
  lnf_eq_zero.2 (ht_ln_right h)

/-- If no line contains three points of `A`, a third point is off the line of two others. -/
private theorem lnf_ne_zero {A : Finset Pt} (hG : Gen A) (hA : ∀ v, (ptsOn A v).card ≤ 2)
    {a b c : Pt}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    lnf (ln a b) c ≠ 0 := by
  classical
  intro h
  have : ({a, b, c} : Finset Pt) ⊆ ptsOn A (ln a b) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_ptsOn.2 ⟨ha, ht_ln_left _ _⟩
    · exact mem_ptsOn.2 ⟨hb, ht_ln_right (hG.ne ha hb hab)⟩
    · exact mem_ptsOn.2 ⟨hc, lnf_eq_zero.1 h⟩
  have h1 := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h1
  exact absurd (h1.trans (hA _)) (by norm_num)

/-- An affine function vanishing at three points that are not collinear vanishes. -/
private theorem IsLin.eq_zero {f : Pt → ℝ} (hf : IsLin f) {a b c : Pt} (hab : a.1 ≠ b.1)
    (h : lnf (ln a b) c ≠ 0) (h1 : f a = 0) (h2 : f b = 0) (h3 : f c = 0) : ∀ p, f p = 0 := by
  obtain ⟨t, ht⟩ := hf.of_line hab (lnf_ln_left a b) (lnf_ln_right hab) h1 h2
  rw [ht] at h3
  have := (mul_eq_zero.1 h3).resolve_left h
  intro p; rw [ht, this, mul_zero]

private theorem exists_three_ne : ∀ i j : Fin 7, ∃ k l m : Fin 7, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧
    j ≠ l ∧ i ≠ m ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by decide

/-- A cubic through seven points of a conic without collinear triples is divisible by the
conic. -/
private theorem conic_dvd {A : Finset Pt} (hG : Gen A) (hA : ∀ v, (ptsOn A v).card ≤ 2)
    {q : Fin 6 → ℝ}
    (hq0 : q ≠ 0) (hq : ∀ a ∈ A, quad q a = 0) {f : Pt → ℝ} (hf : IsCub f)
    (hfA : ∀ a ∈ A, f a = 0) (hcard : 7 ≤ A.card) :
    ∃ l, IsLin l ∧ ∀ p, f p = quad q p * l p := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hcard
  have eB := B.equivFinOfCardEq hB
  set a : Fin 7 → Pt := fun i => (eB.symm i : Pt) with ha
  have haA : ∀ i, a i ∈ A := fun i => hBA (eB.symm i).2
  have hne : ∀ i j, i ≠ j → a i ≠ a j := fun i j h e => h (eB.symm.injective (Subtype.ext e))
  have h1 : ∀ i j, i ≠ j → (a i).1 ≠ (a j).1 := fun i j h => hG.ne (haA i) (haA j) (hne i j h)
  have h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → lnf (ln (a i) (a j)) (a k) ≠ 0 := fun i j k x y z =>
    lnf_ne_zero hG hA (haA i) (haA j) (haA k) (hne _ _ x) (hne _ _ y) (hne _ _ z)
  have hqz : ∀ i j z, i ≠ j → lnf (ln (a i) (a j)) z = 0 → (a i).1 ≠ z.1 → (a j).1 ≠ z.1 →
      quad q z ≠ 0 := by
    intro i j z hij hz hi hj h
    obtain ⟨g, hg, e⟩ := (show IsQuad (quad q) from ⟨q, fun _ => rfl⟩).of_line (h1 i j hij) hi hj
      (lnf_ln_left _ _) (lnf_ln_right (h1 i j hij)) hz (hq _ (haA i)) (hq _ (haA j)) h
    obtain ⟨k, l, m, k1, k2, l1, l2, m1, m2, kl, km, lm⟩ : ∃ k l m : Fin 7, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧
        j ≠ l ∧ i ≠ m ∧ j ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := exists_three_ne i j
    have hg0 : ∀ k, i ≠ k → j ≠ k → g (a k) = 0 := fun k x y => by
      have := hq _ (haA k)
      rw [e] at this
      exact (mul_eq_zero.1 this).resolve_left (h3 i j k hij x y)
    have := hg.eq_zero (h1 k l kl) (h3 k l m kl km lm) (hg0 k k1 k2) (hg0 l l1 l2) (hg0 m m1 m2)
    exact hq0 (quad_eq_zero fun p => by rw [e, this, mul_zero])
  obtain ⟨z₁, w1, x1, x2, -⟩ := exists_point (ln (a 0) (a 1)) (a 0).1 (a 1).1 0
  obtain ⟨z₂, w2, y1, y2, y3⟩ := exists_point (ln (a 0) (a 1)) (a 0).1 (a 1).1 z₁.1
  obtain ⟨z₃, w3, u1, u2, u3⟩ := exists_point (ln (a 2) (a 3)) (a 2).1 (a 3).1
    (((ln (a 2) (a 3)).2 - (ln (a 0) (a 1)).2) / ((ln (a 0) (a 1)).1 - (ln (a 2) (a 3)).1))
  have hz3 : lnf (ln (a 0) (a 1)) z₃ ≠ 0 := by
    intro h
    by_cases hs : (ln (a 0) (a 1)).1 = (ln (a 2) (a 3)).1
    · have h4 := h3 0 1 2 (by decide) (by decide) (by decide)
      have h5 := lnf_ln_left (a 2) (a 3)
      refine h4 ?_
      simp only [lnf] at *
      rw [hs] at h ⊢
      linarith
    · refine u3 ?_
      rw [div_eq_iff (sub_ne_zero.2 hs)]
      simp only [lnf] at h w3
      linarith
  have q1 := hqz 0 1 z₁ (by decide) w1 x1 x2
  have q2 := hqz 0 1 z₂ (by decide) w2 y1 y2
  have q3 := hqz 2 3 z₃ (by decide) w3 u1 u2
  obtain ⟨l, hl, l1, l2, l3⟩ : ∃ l, IsLin l ∧ l z₁ = f z₁ / quad q z₁ ∧ l z₂ = f z₂ / quad q z₂ ∧
      l z₃ = f z₃ / quad q z₃ := by
    set α := f z₁ / quad q z₁
    set β := f z₂ / quad q z₂
    set γ := f z₃ / quad q z₃
    set v := ln (a 0) (a 1)
    have hd := sub_ne_zero.2 y3
    set t := (α - β) / (z₁.1 - z₂.1)
    have ht : t * (z₁.1 - z₂.1) = α - β := div_mul_cancel₀ _ hd
    set s := (γ - (α + t * (z₃.1 - z₁.1))) / lnf v z₃
    have hs : s * lnf v z₃ = γ - (α + t * (z₃.1 - z₁.1)) := div_mul_cancel₀ _ hz3
    refine ⟨fun p => s * lnf v p + (α + t * (p.1 - z₁.1)), ⟨![-s * v.2 + α - t * z₁.1,
      -s * v.1 + t, s], fun p => by simp [lnf, lin]; ring⟩, ?_, ?_, ?_⟩
    · simp [w1]
    · simp only [w2, mul_zero, zero_add]; linarith
    · simp only [hs]; ring
  refine ⟨l, hl, ?_⟩
  set g : Pt → ℝ := fun p => f p - 1 * (l p * quad q p) with hg
  have hgc : IsCub g := hf.sub_smul (hl.mul_quad ⟨q, fun _ => rfl⟩) 1
  have ga : ∀ i, g (a i) = 0 := fun i => by simp [hg, hfA _ (haA i), hq _ (haA i)]
  have gz : ∀ z, quad q z ≠ 0 → l z = f z / quad q z → g z = 0 := fun z hz h => by
    simp only [hg, h, div_mul_cancel₀ _ hz]; ring
  obtain ⟨h, hh, e1⟩ := hgc.of_line (h1 0 1 (by decide)) x1 x2 y1 y2 y3 (lnf_ln_left _ _)
    (lnf_ln_right (h1 0 1 (by decide))) w1 w2 (ga 0) (ga 1) (gz _ q1 l1) (gz _ q2 l2)
  have ha' : ∀ i, 0 ≠ i → 1 ≠ i → h (a i) = 0 := fun i x y => by
    have := ga i
    rw [e1] at this
    exact (mul_eq_zero.1 this).resolve_left (h3 0 1 i (by decide) x y)
  have hz : h z₃ = 0 := by
    have := gz _ q3 l3
    rw [e1] at this
    exact (mul_eq_zero.1 this).resolve_left hz3
  obtain ⟨k, hk, e2⟩ := hh.of_line (h1 2 3 (by decide)) u1 u2 (lnf_ln_left _ _)
    (lnf_ln_right (h1 2 3 (by decide))) w3 (ha' 2 (by decide) (by decide))
    (ha' 3 (by decide) (by decide)) hz
  have hk' : ∀ i, 0 ≠ i → 1 ≠ i → 2 ≠ i → 3 ≠ i → k (a i) = 0 := fun i x y z w => by
    have := ha' i x y
    rw [e2] at this
    exact (mul_eq_zero.1 this).resolve_left (h3 2 3 i (by decide) z w)
  have := hk.eq_zero (h1 4 5 (by decide)) (h3 4 5 6 (by decide) (by decide) (by decide))
    (hk' 4 (by decide) (by decide) (by decide) (by decide))
    (hk' 5 (by decide) (by decide) (by decide) (by decide))
    (hk' 6 (by decide) (by decide) (by decide) (by decide))
  intro p
  have : g p = 0 := by rw [e1, e2, this]; ring
  simp only [hg] at this
  linarith

/-!
## Lines through a point pair up the points of a conic or of a cubic
-/

private theorem ptsOn_mono {A P : Finset Pt} (h : A ⊆ P) (v : Pt) : ptsOn A v ⊆ ptsOn P v :=
  fun _ hx => mem_ptsOn.2 ⟨h (mem_ptsOn.1 hx).1, (mem_ptsOn.1 hx).2⟩

private theorem ln_mem_verts {P : Finset Pt} (hP : Gen P) {p q : Pt} (hp : p ∈ P) (hq : q ∈ P)
    (h : p ≠ q) : ln p q ∈ verts P :=
  (mem_verts hP).2 ⟨p, hp, q, hq, h, ht_ln_left p q, ht_ln_right (hP.ne hp hq h)⟩

/-- All but `6 * k` of the points of a conic are paired up by the lines through a point `p` off the
conic at which the set is covered by `k` cubics. -/
private theorem pair_conic {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA : ∀ v, (ptsOn A v).card ≤ 2)
    {q : Fin 6 → ℝ} (hq0 : q ≠ 0) (hqA : ∀ a ∈ A, quad q a = 0)
    (hqP : ∀ a ∈ P, quad q a = 0 → a ∈ A) {p : Pt} (hp : p ∈ P) (hpA : p ∉ A) {k : ℕ}
    (hk : Covered P p k) {S : Finset Pt} (hSA : S ⊆ A)
    (hS : ∀ a ∈ S, ∀ b ∈ A, ht b (ln p a).1 = (ln p a).2 → b = a) : S.card ≤ 6 * k := by
  classical
  obtain ⟨lab, h1, h2⟩ := hk
  by_contra hlt
  have hne : ∀ a ∈ A, p ≠ a := fun a ha e => hpA (e ▸ ha)
  have hx : ∀ a ∈ A, p.1 ≠ a.1 := fun a ha => hP.ne hp (hAP ha) (hne a ha)
  have hV : ∀ a ∈ A, ln p a ∈ verts P := fun a ha => ln_mem_verts hP hp (hAP ha) (hne a ha)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := Finset.range k) (f := fun a => lab (ln p a)) (n := 6)
    (fun a ha => Finset.mem_range.2 (h1 _ (hV a (hSA ha)) (ht_ln_left _ _)))
    (by rw [Finset.card_range]; omega)
  set S' := S.filter fun a => lab (ln p a) = i with hS'
  have hS'S : ∀ a ∈ S', a ∈ S := fun a ha => (Finset.mem_filter.1 ha).1
  have hS'i : ∀ a ∈ S', lab (ln p a) = i := fun a ha => (Finset.mem_filter.1 ha).2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S'.card by omega)
  have haA := hSA (hS'S a ha)
  have hbA := hSA (hS'S b hb)
  have hba : ln p a ≠ ln p b := fun e => hab
    (hS a (hS'S a ha) b hbA (by rw [e]; exact ht_ln_right (hx b hbA))).symm
  rcases h2 i with h3 | ⟨c, hc0, hcp, h3⟩
  · exact hba (h3 _ (hV a haA) (ht_ln_left _ _) (hS'i a ha) _ (hV b hbA) (ht_ln_left _ _)
      (hS'i b hb))
  · have hon : ∀ a ∈ S', cub c a = 0 := fun a ha =>
      (h3 _ (hV a (hSA (hS'S a ha))) (ht_ln_left _ _) (hS'i a ha)).2 a
        (mem_ptsOn.2 ⟨hAP (hSA (hS'S a ha)), ht_ln_right (hx a (hSA (hS'S a ha)))⟩)
    obtain ⟨l, hl, e⟩ := conic_dvd (A := S') (hP.subset fun a ha => hAP (hSA (hS'S a ha)))
      (fun v => (Finset.card_le_card (ptsOn_mono (fun a ha => hSA (hS'S a ha)) v)).trans (hA v))
      hq0 (fun a ha => hqA a (hSA (hS'S a ha))) (f := cub c) ⟨c, fun _ => rfl⟩ hon hi
    have hlp : l p = 0 := by
      rw [e] at hcp
      exact (mul_eq_zero.1 hcp).resolve_left fun h => hpA (hqP p hp h)
    have third : ∀ a ∈ S', ∃ y ∈ P, y ≠ p ∧ ht y (ln p a).1 = (ln p a).2 ∧ l y = 0 := by
      intro a ha
      have haA := hSA (hS'S a ha)
      obtain ⟨c3, h4⟩ := h3 _ (hV a haA) (ht_ln_left _ _) (hS'i a ha)
      obtain ⟨y, hy, hyp, hya, -⟩ := exists_third c3 (mem_ptsOn.2 ⟨hp, ht_ln_left p a⟩)
        (mem_ptsOn.2 ⟨hAP haA, ht_ln_right (hx a haA)⟩) (hne a haA)
      have h5 := h4 y hy
      obtain ⟨hyP, hyv⟩ := mem_ptsOn.1 hy
      rw [e] at h5
      refine ⟨y, hyP, hyp, hyv, (mul_eq_zero.1 h5).resolve_left fun h => hya ?_⟩
      exact hS a (hS'S a ha) y (hqP y hyP h) hyv
    obtain ⟨y, hy, hyp, hyv, hly⟩ := third a ha
    obtain ⟨z, hz, hzp, hzv, hlz⟩ := third b hb
    obtain ⟨t, ht⟩ := hl.of_line (hP.ne hp hy hyp.symm) (lnf_ln_left p a)
      (lnf_eq_zero.2 hyv) hlp hly
    rw [ht] at hlz
    rcases mul_eq_zero.1 hlz with h | h
    · refine hba ?_
      rw [eq_ln (hP.ne hp hz hzp.symm) (ht_ln_left p a) (lnf_eq_zero.1 h),
        eq_ln (hP.ne hp hz hzp.symm) (ht_ln_left p b) hzv]
    · exact hc0 (cub_eq_zero fun p => by rw [e, ht, h, mul_zero, mul_zero])

private theorem quad_lnf (v : Pt) : ∃ q : Fin 6 → ℝ, q ≠ 0 ∧ ∀ p, lnf v p = quad q p := by
  refine ⟨![-v.2, -v.1, 1, 0, 0, 0], fun h => ?_, fun p => by simp [lnf, quad]; ring⟩
  have := congrFun h 2
  simp at this

/-- A line contains at most three points of an irreducible cubic. -/
private theorem card_line_cubic {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {S : Finset Pt} (hSP : S ⊆ P) (hS : ∀ a ∈ S, cub c a = 0) {v : Pt}
    (hv : ∀ a ∈ S, ht a v.1 = v.2) : S.card ≤ 3 := by
  by_contra hlt
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
  have eB := B.equivFinOfCardEq hB
  set a : Fin 4 → Pt := fun i => (eB.symm i : Pt) with ha
  have haS : ∀ i, a i ∈ S := fun i => hBS (eB.symm i).2
  have h1 : ∀ i j, i ≠ j → (a i).1 ≠ (a j).1 := fun i j h =>
    hP.ne (hSP (haS i)) (hSP (haS j)) fun e => h (eB.symm.injective (Subtype.ext e))
  obtain ⟨g, ⟨q, hq⟩, e⟩ := (show IsCub (cub c) from ⟨c, fun _ => rfl⟩).of_line (v := v)
    (h1 0 1 (by decide)) (h1 0 2 (by decide)) (h1 1 2 (by decide)) (h1 0 3 (by decide))
    (h1 1 3 (by decide)) (h1 2 3 (by decide)) (lnf_eq_zero.2 (hv _ (haS 0)))
    (lnf_eq_zero.2 (hv _ (haS 1))) (lnf_eq_zero.2 (hv _ (haS 2))) (lnf_eq_zero.2 (hv _ (haS 3)))
    (hS _ (haS 0)) (hS _ (haS 1)) (hS _ (haS 2)) (hS _ (haS 3))
  obtain ⟨q', hq0', hq'⟩ := quad_lnf v
  refine hc ⟨q', q, hq0', fun h => hc0 (cub_eq_zero fun p => ?_), fun p hp => ?_⟩
  · rw [e, hq, h]; simp [quad]
  · rw [e, hq, hq'] at hp; exact mul_eq_zero.1 hp

/-- A class of lines through `p` with many points of an irreducible cubic comes from this cubic. -/
private theorem class_cubic {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {p : Pt} (hp : p ∈ P) {k : ℕ} (hk : Covered P p k) {S : Finset Pt}
    (hSP : S ⊆ P) (hpS : p ∉ S) (hS : ∀ a ∈ S, cub c a = 0) (hlt : 18 * k < S.card) :
    cub c p = 0 ∧ ∃ a ∈ S, (ptsOn P (ln p a)).card = 3 ∧ ∀ q ∈ ptsOn P (ln p a), cub c q = 0 := by
  classical
  obtain ⟨lab, h1, h2⟩ := hk
  have hne : ∀ a ∈ S, p ≠ a := fun a ha e => hpS (e ▸ ha)
  have hx : ∀ a ∈ S, p.1 ≠ a.1 := fun a ha => hP.ne hp (hSP ha) (hne a ha)
  have hV : ∀ a ∈ S, ln p a ∈ verts P := fun a ha => ln_mem_verts hP hp (hSP ha) (hne a ha)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := Finset.range k) (f := fun a => lab (ln p a)) (n := 18)
    (fun a ha => Finset.mem_range.2 (h1 _ (hV a ha) (ht_ln_left _ _)))
    (by rw [Finset.card_range]; omega)
  set S' := S.filter fun a => lab (ln p a) = i with hS'
  have hS'S : ∀ a ∈ S', a ∈ S := fun a ha => (Finset.mem_filter.1 ha).1
  have hS'i : ∀ a ∈ S', lab (ln p a) = i := fun a ha => (Finset.mem_filter.1 ha).2
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < S'.card by omega)
  rcases h2 i with h3 | ⟨d, hd0, hdp, h3⟩
  · exfalso
    have := card_line_cubic hP hc0 hc (S := S') (v := ln p a) (fun b hb => hSP (hS'S b hb))
      (fun b hb => hS b (hS'S b hb)) fun b hb => by
        rw [h3 _ (hV a (hS'S a ha)) (ht_ln_left _ _) (hS'i a ha) _ (hV b (hS'S b hb))
          (ht_ln_left _ _) (hS'i b hb)]
        exact ht_ln_right (hx b (hS'S b hb))
    omega
  · have hon : ∀ a ∈ S', cub d a = 0 := fun a ha =>
      (h3 _ (hV a (hS'S a ha)) (ht_ln_left _ _) (hS'i a ha)).2 a
        (mem_ptsOn.2 ⟨hSP (hS'S a ha), ht_ln_right (hx a (hS'S a ha))⟩)
    obtain ⟨t, ht⟩ := (bezout hc0 (d := d) (S := S')
      (hP.subset fun b hb => hSP (hS'S b hb)) (fun b hb => ⟨hS b (hS'S b hb), hon b hb⟩)
      (by omega)).resolve_right hc
    have ht0 : t ≠ 0 := fun h => hd0 (cub_eq_zero fun p => by rw [ht, h, zero_mul])
    have hdc : ∀ q, cub d q = 0 → cub c q = 0 := fun q hq => by
      rw [ht] at hq; exact (mul_eq_zero.1 hq).resolve_left ht0
    obtain ⟨c3, h4⟩ := h3 _ (hV a (hS'S a ha)) (ht_ln_left _ _) (hS'i a ha)
    exact ⟨hdc p hdp, a, hS'S a ha, c3, fun q hq => hdc q (h4 q hq)⟩

/-!
## Tangents of irreducible cubics
-/

/-- First partial derivative of `cub c`. -/
private def gx (c : Fin 10 → ℝ) (p : Pt) : ℝ :=
  c 1 + 2 * c 3 * p.1 + c 4 * p.2 + 3 * c 6 * p.1 ^ 2 + 2 * c 7 * p.1 * p.2 + c 8 * p.2 ^ 2

/-- Second partial derivative of `cub c`. -/
private def gy (c : Fin 10 → ℝ) (p : Pt) : ℝ :=
  c 2 + c 4 * p.1 + 2 * c 5 * p.2 + c 7 * p.1 ^ 2 + 2 * c 8 * p.1 * p.2 + 3 * c 9 * p.2 ^ 2

/-- The second-order coefficient of `cub c` at `p` in the direction `(1, m)`. -/
private def s2 (c : Fin 10 → ℝ) (p : Pt) (m : ℝ) : ℝ :=
  c 3 + c 4 * m + c 5 * m ^ 2 + 3 * c 6 * p.1 + c 7 * (p.2 + 2 * p.1 * m) +
    c 8 * (2 * p.2 * m + p.1 * m ^ 2) + 3 * c 9 * p.2 * m ^ 2

/-- The third-order coefficient of `cub c` in the direction `(1, m)`. -/
private def s3 (c : Fin 10 → ℝ) (m : ℝ) : ℝ := c 6 + c 7 * m + c 8 * m ^ 2 + c 9 * m ^ 3

private theorem cub_line (c : Fin 10 → ℝ) (p : Pt) (m s : ℝ) :
    cub c (p.1 + s, p.2 + s * m) =
      cub c p + s * (gx c p + m * gy c p) + s ^ 2 * s2 c p m + s ^ 3 * s3 c m := by
  simp only [cub, gx, gy, s2, s3]; ring

private theorem cub_line' (c : Fin 10 → ℝ) {p z : Pt} {m : ℝ} (h : z.2 - p.2 = (z.1 - p.1) * m) :
    cub c z = cub c p + (z.1 - p.1) * (gx c p + m * gy c p) + (z.1 - p.1) ^ 2 * s2 c p m +
      (z.1 - p.1) ^ 3 * s3 c m := by
  rw [← cub_line]
  congr 1
  ext <;> simp only <;> linarith

/-- An irreducible cubic does not vanish on a line. -/
private theorem not_line {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) {p : Pt} {m : ℝ}
    (h0 : cub c p = 0) (h1 : gx c p + m * gy c p = 0) (h2 : s2 c p m = 0) (h3 : s3 c m = 0) :
    False := by
  have h : ∀ s, cub c (p.1 + s, p.2 + s * m) = 0 := fun s => by
    rw [cub_line, h0, h1, h2, h3]; ring
  obtain ⟨g, ⟨q, hq⟩, e⟩ := (show IsCub (cub c) from ⟨c, fun _ => rfl⟩).of_line
    (v := (m, p.2 - m * p.1)) (p := (p.1 + 0, p.2 + 0 * m)) (q := (p.1 + 1, p.2 + 1 * m))
    (r := (p.1 + 2, p.2 + 2 * m)) (s := (p.1 + 3, p.2 + 3 * m)) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp [lnf]) (by simp [lnf]; ring) (by simp [lnf]; ring)
    (by simp [lnf]; ring) (h 0) (h 1) (h 2) (h 3)
  obtain ⟨q', hq0', hq'⟩ := quad_lnf (m, p.2 - m * p.1)
  refine hc ⟨q', q, hq0', fun h => hc0 (cub_eq_zero fun p => ?_), fun p hp => ?_⟩
  · rw [e, hq, h]; simp [quad]
  · rw [e, hq, hq'] at hp; exact mul_eq_zero.1 hp

/-- An irreducible cubic has few common points with a curve of degree at most two. -/
private theorem quad_common {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) {q : Fin 6 → ℝ}
    (hq : q ≠ 0) {S : Finset Pt} (hS : Set.InjOn Prod.fst (S : Set Pt))
    (h : ∀ p ∈ S, cub c p = 0 ∧ quad q p = 0) : S.card ≤ 18 := by
  by_contra hlt
  obtain ⟨d, hd⟩ := (show IsQuad (quad q) from ⟨q, fun _ => rfl⟩).isCub
  obtain ⟨t, ht⟩ := (bezout hc0 (d := d) hS
    (fun p hp => ⟨(h p hp).1, by rw [← hd]; exact (h p hp).2⟩)
    (by omega)).resolve_right hc
  exact hc ⟨q, q, hq, hq, fun p hp => Or.inl (by rw [hd, ht, hp, mul_zero])⟩

/-- The value of the projective Hessian determinant of `cub c`. -/
private def hs (c : Fin 10 → ℝ) (p : Pt) : ℝ :=
  let xx := 2 * c 3 + 6 * c 6 * p.1 + 2 * c 7 * p.2
  let xy := c 4 + 2 * c 7 * p.1 + 2 * c 8 * p.2
  let yy := 2 * c 5 + 2 * c 8 * p.1 + 6 * c 9 * p.2
  let xz := 2 * c 1 + 2 * c 3 * p.1 + c 4 * p.2
  let yz := 2 * c 2 + c 4 * p.1 + 2 * c 5 * p.2
  let zz := 6 * c 0 + 2 * c 1 * p.1 + 2 * c 2 * p.2
  xx * (yy * zz - yz ^ 2) - xy * (xy * zz - xz * yz) + xz * (xy * yz - xz * yy)

private theorem isCub_hs (c : Fin 10 → ℝ) : IsCub (hs c) := by
  have l : ∀ a b d : ℝ, IsLin fun p : Pt => a + b * p.1 + d * p.2 := fun a b d =>
    ⟨![a, b, d], fun p => by simp [lin]⟩
  have hsub : ∀ {f g : Pt → ℝ}, IsQuad f → IsQuad g → IsQuad fun p => f p - g p := by
    rintro f g ⟨q, hq⟩ ⟨r, hr⟩
    exact ⟨fun i => q i - r i, fun p => by simp only [hq, hr, quad]; ring⟩
  have hx := l (2 * c 3) (6 * c 6) (2 * c 7)
  have hxy := l (c 4) (2 * c 7) (2 * c 8)
  have hyy := l (2 * c 5) (2 * c 8) (6 * c 9)
  have hxz := l (2 * c 1) (2 * c 3) (c 4)
  have hyz := l (2 * c 2) (c 4) (2 * c 5)
  have hzz := l (6 * c 0) (2 * c 1) (2 * c 2)
  have h1 := hx.mul_quad (hsub (hyy.mul hzz) (hyz.mul hyz))
  have h2 := hxy.mul_quad (hsub (hxy.mul hzz) (hxz.mul hyz))
  have h3 := hxz.mul_quad (hsub (hxy.mul hyz) (hxz.mul hyy))
  obtain ⟨d, hd⟩ := (h1.sub_smul h2 1).sub_smul h3 (-1)
  exact ⟨d, fun p => by rw [← hd]; simp only [hs]; ring⟩

/-- An irreducible cubic has at most 18 inflection points with a tangent that is not vertical. -/
private theorem card_flex {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt))
    (h : ∀ p ∈ S, cub c p = 0 ∧ gy c p ≠ 0 ∧ ∃ m, gx c p + m * gy c p = 0 ∧ s2 c p m = 0) :
    S.card ≤ 18 := by
  by_contra hlt
  obtain ⟨d, hd⟩ := isCub_hs c
  have key : ∀ p : Pt, ∀ m, cub c p = 0 → gx c p + m * gy c p = 0 → s2 c p m = 0 →
      hs c p = 0 ∧ (hs c (p.1 + 1, p.2 + 1 * m) - hs c (p.1 + -1, p.2 + -1 * m)) * 8 -
        (hs c (p.1 + 2, p.2 + 2 * m) - hs c (p.1 + -2, p.2 + -2 * m)) =
          -288 * s3 c m * gy c p ^ 2 := by
    rintro ⟨x, y⟩ m h0 h1 h2
    have e0 : c 0 = -(c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) + c 5 * y ^ 2 +
        c 6 * x ^ 3 + c 7 * (x ^ 2 * y) + c 8 * (x * y ^ 2) + c 9 * y ^ 3) := by
      simp only [cub] at h0; linarith
    have e1 : c 1 = -(2 * c 3 * x + c 4 * y + 3 * c 6 * x ^ 2 + 2 * c 7 * x * y + c 8 * y ^ 2 +
        m * (c 2 + c 4 * x + 2 * c 5 * y + c 7 * x ^ 2 + 2 * c 8 * x * y + 3 * c 9 * y ^ 2)) := by
      simp only [gx, gy] at h1; linarith
    have e3 : c 3 = -(c 4 * m + c 5 * m ^ 2 + 3 * c 6 * x + c 7 * (y + 2 * x * m) +
        c 8 * (2 * y * m + x * m ^ 2) + 3 * c 9 * y * m ^ 2) := by
      simp only [s2] at h2; linarith
    constructor
    · simp only [hs]
      rw [e0, e1, e3]; ring
    · simp only [hs, s3, gy]
      rw [e0, e1, e3]; ring
  obtain ⟨t, ht⟩ := (bezout hc0 (d := d) hS (fun p hp => by
    obtain ⟨h0, -, m, h1, h2⟩ := h p hp
    exact ⟨h0, by rw [← hd]; exact (key p m h0 h1 h2).1⟩) (by omega)).resolve_right hc
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨h0, h4, m, h1, h2⟩ := h p hp
  have h5 := (key p m h0 h1 h2).2
  rw [hd, hd, hd, hd, ht, ht, ht, ht, cub_line, cub_line, cub_line, cub_line, h0, h1, h2] at h5
  have h6 : s3 c m * gy c p ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact not_line hc0 hc h0 h1 h2 h7
  · exact h4 (pow_eq_zero_iff (two_ne_zero)|>.1 h7)

/-- The points of an irreducible cubic whose tangent passes through `z`. -/
private theorem card_polar {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) (z : Pt)
    {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt))
    (h : ∀ p ∈ S, cub c p = 0 ∧ gx c p * (z.1 - p.1) + gy c p * (z.2 - p.2) = 0) :
    S.card ≤ 18 := by
  set q : Fin 6 → ℝ := ![3 * c 0 + c 1 * z.1 + c 2 * z.2, 2 * c 1 + 2 * c 3 * z.1 + c 4 * z.2,
    2 * c 2 + c 4 * z.1 + 2 * c 5 * z.2, c 3 + 3 * c 6 * z.1 + c 7 * z.2,
    c 4 + 2 * c 7 * z.1 + 2 * c 8 * z.2, c 5 + c 8 * z.1 + 3 * c 9 * z.2] with hq
  have hqe : ∀ p, quad q p =
      gx c p * (z.1 - p.1) + gy c p * (z.2 - p.2) + 3 * cub c p := fun p => by
    simp only [hq, quad, gx, gy, cub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  by_cases hq0 : q = 0
  · by_contra hlt
    obtain ⟨p, hp, hpz⟩ : ∃ p ∈ S, p.1 ≠ z.1 := by
      by_contra hcon
      push Not at hcon
      have : S.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
        hS (by exact_mod_cast ha) (by exact_mod_cast hb) ((hcon a ha).trans (hcon b hb).symm)
      omega
    have h0 : ∀ p, gx c p * (z.1 - p.1) + gy c p * (z.2 - p.2) + 3 * cub c p = 0 := fun p => by
      rw [← hqe, hq0]; simp [quad]
    set m := (p.2 - z.2) / (p.1 - z.1) with hm
    have hm' : m * (p.1 - z.1) = p.2 - z.2 := div_mul_cancel₀ _ (sub_ne_zero.2 hpz)
    have e : ∀ s : ℝ, 3 * cub c z + 2 * (gx c z + m * gy c z) * s + s2 c z m * s ^ 2 = 0 := by
      intro s
      have := h0 (z.1 + s, z.2 + s * m)
      rw [← this, cub_line]
      simp only [gx, gy, cub, s2, s3]
      ring
    have e0 := e 0
    have e1 := e 1
    have e2 := e (-1)
    have f0 : cub c z = 0 := by linarith
    have f2 : s2 c z m = 0 := by linarith
    have f1 : gx c z + m * gy c z = 0 := by linarith
    have f3 := cub_line' c (p := z) (z := p) (m := m) (by linarith)
    rw [(h p hp).1, f0, f1, f2] at f3
    have f4 : (p.1 - z.1) ^ 3 * s3 c m = 0 := by linarith
    exact not_line hc0 hc f0 f1 f2
      ((mul_eq_zero.1 f4).resolve_left (pow_ne_zero 3 (sub_ne_zero.2 hpz)))
  · exact quad_common hc0 hc hq0 hS fun p hp => ⟨(h p hp).1, by
      rw [hqe, (h p hp).1, (h p hp).2]; ring⟩

/-- The points of an irreducible cubic whose tangent has the slope `m`. -/
private theorem card_polar_inf {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) (m : ℝ)
    {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt))
    (h : ∀ p ∈ S, cub c p = 0 ∧ gx c p + m * gy c p = 0) : S.card ≤ 18 := by
  set q : Fin 6 → ℝ := ![c 1 + m * c 2, 2 * c 3 + m * c 4, c 4 + 2 * m * c 5, 3 * c 6 + m * c 7,
    2 * c 7 + 2 * m * c 8, c 8 + 3 * m * c 9] with hq
  have hqe : ∀ p, quad q p = gx c p + m * gy c p := fun p => by
    simp only [hq, quad, gx, gy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  by_cases hq0 : q = 0
  · by_contra hlt
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    have h0 : ∀ p, gx c p + m * gy c p = 0 := fun p => by rw [← hqe, hq0]; simp [quad]
    have e : ∀ s : ℝ, 2 * s2 c p m * s + 3 * s3 c m * s ^ 2 = 0 := by
      intro s
      have h1 := h0 (p.1 + s, p.2 + s * m)
      have h2 := h0 p
      simp only [gx, gy, s2, s3] at *
      linear_combination h1 - h2
    have e1 := e 1
    have e2 := e (-1)
    exact not_line hc0 hc (h p hp).1 (h p hp).2 (by linarith) (by linarith)
  · exact quad_common hc0 hc hq0 hS fun p hp => ⟨(h p hp).1, by rw [hqe, (h p hp).2]⟩

/-- The points of an irreducible cubic with a vertical tangent. -/
private theorem card_vert {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt)) (h : ∀ p ∈ S, cub c p = 0 ∧ gy c p = 0) :
    S.card ≤ 18 := by
  set q : Fin 6 → ℝ := ![c 2, c 4, 2 * c 5, c 7, 2 * c 8, 3 * c 9] with hq
  have hqe : ∀ p, quad q p = gy c p := fun p => by
    simp only [hq, quad, gy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  by_cases hq0 : q = 0
  · by_contra hlt
    have h2 := congrFun hq0 0
    have h4 := congrFun hq0 1
    have h5 := congrFun hq0 2
    have h7 := congrFun hq0 3
    have h8 := congrFun hq0 4
    have h9 := congrFun hq0 5
    simp only [hq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at *
    have h5' : c 5 = 0 := by linarith
    have h8' : c 8 = 0 := by linarith
    have h9' : c 9 = 0 := by linarith
    obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
    have eB := B.equivFinOfCardEq hB
    set a : Fin 4 → Pt := fun i => (eB.symm i : Pt) with ha
    have haS : ∀ i, a i ∈ S := fun i => hBS (eB.symm i).2
    have h1 : ∀ i j, i ≠ j → (a i).1 ≠ (a j).1 := fun i j h e =>
      h (eB.symm.injective (Subtype.ext (hS (by exact_mod_cast haS i) (by exact_mod_cast haS j) e)))
    have e : ∀ i, c 0 + c 1 * (a i).1 + c 3 * (a i).1 ^ 2 + c 6 * (a i).1 ^ 3 = 0 := fun i => by
      have := (h _ (haS i)).1
      simp only [cub, h2, h4, h5', h7, h8', h9'] at this
      linarith
    obtain ⟨g0, g1, g2, g3⟩ := poly3_zero (h1 0 1 (by decide)) (h1 0 2 (by decide))
      (h1 1 2 (by decide)) (h1 0 3 (by decide)) (h1 1 3 (by decide)) (h1 2 3 (by decide))
      (e 0) (e 1) (e 2) (e 3)
    exact hc0 (cub_eq_zero fun p => by simp [cub, g0, g1, g2, g3, h2, h4, h5', h7, h8', h9'])
  · exact quad_common hc0 hc hq0 hS fun p hp => ⟨(h p hp).1, by rw [hqe, (h p hp).2]⟩

/-!
## A Cayley-Bacharach grid with a tangency
-/

private theorem lnf_line (R p : Pt) (m s : ℝ) :
    lnf R (p.1 + s, p.2 + s * m) = lnf R p + s * (m - R.1) := by
  simp only [lnf]; ring

/-- Rows `R1`, `R2` pass through `p`, the cubic `cub c` is tangent at `p` to the line of slope `m`,
and vanishes at the six points `xij ∈ Ri ∩ Cj`. Then on the tangent line `cub c` is a multiple of
`R1 * R2 * R3`. -/
private theorem tangent_grid {c : Fin 10 → ℝ} {p : Pt} {m : ℝ} (h0 : cub c p = 0)
    (h1 : gx c p + m * gy c p = 0) {x11 x12 x21 x22 x31 x32 R1 R2 R3 C1 C2 : Pt}
    (r11 : lnf R1 x11 = 0) (r12 : lnf R1 x12 = 0) (r1p : lnf R1 p = 0)
    (r21 : lnf R2 x21 = 0) (r22 : lnf R2 x22 = 0) (r2p : lnf R2 p = 0)
    (r31 : lnf R3 x31 = 0) (r32 : lnf R3 x32 = 0)
    (c11 : lnf C1 x11 = 0) (c21 : lnf C1 x21 = 0) (c31 : lnf C1 x31 = 0)
    (c12 : lnf C2 x12 = 0) (c22 : lnf C2 x22 = 0) (c32 : lnf C2 x32 = 0)
    (d11 : x11.1 ≠ x21.1) (d12 : x11.1 ≠ x31.1) (d13 : x21.1 ≠ x31.1)
    (d21 : x12.1 ≠ x22.1) (d22 : x12.1 ≠ x32.1) (d23 : x22.1 ≠ x32.1)
    (n12 : lnf C1 x12 ≠ 0) (n22 : lnf C1 x22 ≠ 0) (n32 : lnf C1 x32 ≠ 0)
    (np1 : lnf C1 p ≠ 0) (np2 : lnf C2 p ≠ 0)
    (f11 : cub c x11 = 0) (f12 : cub c x12 = 0) (f21 : cub c x21 = 0) (f22 : cub c x22 = 0)
    (f31 : cub c x31 = 0) (f32 : cub c x32 = 0) :
    ∃ l : ℝ, ∀ s : ℝ, cub c (p.1 + s, p.2 + s * m) =
      l * (lnf R1 (p.1 + s, p.2 + s * m) * (lnf R2 (p.1 + s, p.2 + s * m) *
        lnf R3 (p.1 + s, p.2 + s * m))) := by
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := exists_point C1 x11.1 x21.1 x31.1
  have aux : ∀ {R a b : Pt}, lnf R a = 0 → lnf R b = 0 → lnf C1 a = 0 → lnf C1 b ≠ 0 →
      a.1 ≠ z.1 → lnf R z ≠ 0 := by
    intro R a b h1 h2 h3 h4 h5 h6
    refine h4 ?_
    simp only [lnf] at *
    have e : (R.1 - C1.1) * (a.1 - z.1) = 0 := by linear_combination h3 - h1 - hz + h6
    have e1 : R.1 = C1.1 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 h5))
    have e2 : R.2 = C1.2 := by rw [e1] at h6; linarith
    rw [e1, e2] at h2; linarith
  have hR1 := aux r11 r12 c11 n12 hz1
  have hR2 := aux r21 r22 c21 n22 hz2
  have hR3 := aux r31 r32 c31 n32 hz3
  set r : Pt → ℝ := fun p => lnf R1 p * (lnf R2 p * lnf R3 p) with hr
  have hrc : IsCub r := (isLin_lnf R1).mul_quad ((isLin_lnf R2).mul (isLin_lnf R3))
  have hrz : r z ≠ 0 := mul_ne_zero hR1 (mul_ne_zero hR2 hR3)
  set lam := cub c z / r z with hlam
  set g : Pt → ℝ := fun p => cub c p - lam * r p with hg
  have hgc : IsCub g := (show IsCub (cub c) from ⟨c, fun _ => rfl⟩).sub_smul hrc _
  have g0 : ∀ p, cub c p = 0 → r p = 0 → g p = 0 := fun p h1 h2 => by simp [hg, h1, h2]
  have hgz : g z = 0 := by simp only [hg, hlam]; rw [div_mul_cancel₀ _ hrz, sub_self]
  have q11 := g0 x11 f11 (by simp [hr, r11])
  have q12 := g0 x12 f12 (by simp [hr, r12])
  have q21 := g0 x21 f21 (by simp [hr, r21])
  have q22 := g0 x22 f22 (by simp [hr, r22])
  have q31 := g0 x31 f31 (by simp [hr, r31])
  have q32 := g0 x32 f32 (by simp [hr, r32])
  obtain ⟨h, hh, e1⟩ := hgc.of_line d11 d12 d13 hz1 hz2 hz3 c11 c21 c31 hz q11 q21 q31 hgz
  have p12 : h x12 = 0 := by rw [e1] at q12; exact (mul_eq_zero.1 q12).resolve_left n12
  have p22 : h x22 = 0 := by rw [e1] at q22; exact (mul_eq_zero.1 q22).resolve_left n22
  have p32 : h x32 = 0 := by rw [e1] at q32; exact (mul_eq_zero.1 q32).resolve_left n32
  obtain ⟨k, ⟨κ, hκ⟩, e2⟩ := hh.of_line d21 d22 d23 c12 c22 c32 p12 p22 p32
  have hky : ∀ s : ℝ, k (p.1 + s, p.2 + s * m) = k p + s * (κ 1 + κ 2 * m) := by
    intro s; rw [hκ, hκ]; simp only [lin]; ring
  set Φ0 := s2 c p m - lam * ((m - R1.1) * (m - R2.1) * lnf R3 p) with hΦ0
  set Φ1 := s3 c m - lam * ((m - R1.1) * (m - R2.1) * (m - R3.1)) with hΦ1
  have hgy : ∀ s : ℝ, g (p.1 + s, p.2 + s * m) = s ^ 2 * (Φ0 + s * Φ1) := by
    intro s
    simp only [hg, hr]
    rw [cub_line, h0, h1, lnf_line R1, lnf_line R2, lnf_line R3, r1p, r2p, hΦ0, hΦ1]
    ring
  have hgy' : ∀ s : ℝ, g (p.1 + s, p.2 + s * m) = (lnf C1 p + s * (m - C1.1)) *
      ((lnf C2 p + s * (m - C2.1)) * (k p + s * (κ 1 + κ 2 * m))) := by
    intro s
    rw [e1, e2, lnf_line C1, lnf_line C2, hky]
  have k0 : k p = 0 := by
    have e := (hgy 0).symm.trans (hgy' 0)
    have e' : lnf C1 p * (lnf C2 p * k p) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e').resolve_left np1)).resolve_left np2
  have k1 : κ 1 + κ 2 * m = 0 := by
    have e : ∀ s : ℝ, s ≠ 0 → lnf C1 p * lnf C2 p * (κ 1 + κ 2 * m) +
        ((lnf C1 p * (m - C2.1) + (m - C1.1) * lnf C2 p) * (κ 1 + κ 2 * m) - Φ0) * s +
        ((m - C1.1) * (m - C2.1) * (κ 1 + κ 2 * m) - Φ1) * s ^ 2 = 0 := by
      intro s hs
      have e := (hgy s).symm.trans (hgy' s)
      rw [k0] at e
      have : s * (lnf C1 p * lnf C2 p * (κ 1 + κ 2 * m) +
          ((lnf C1 p * (m - C2.1) + (m - C1.1) * lnf C2 p) * (κ 1 + κ 2 * m) - Φ0) * s +
          ((m - C1.1) * (m - C2.1) * (κ 1 + κ 2 * m) - Φ1) * s ^ 2) = 0 := by
        linear_combination -e
      exact (mul_eq_zero.1 this).resolve_left hs
    obtain ⟨h1, -, -⟩ := poly2_zero (x := 1) (y := -1) (z := 2) (by norm_num) (by norm_num)
      (by norm_num) (e 1 one_ne_zero) (e (-1) (by norm_num)) (e 2 two_ne_zero)
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero np1 np2)
  refine ⟨lam, fun s => ?_⟩
  have e := hgy' s
  rw [k0, k1] at e
  have : g (p.1 + s, p.2 + s * m) = 0 := by rw [e]; ring
  simp only [hg, hr] at this
  linarith

/-- The tangent grid in which `x31 = x32 = a`, the row `R3` is the tangent at `a` (slope `μ`), and
the column `C1` is not tangent there. -/
private theorem tangent_grid2 {c : Fin 10 → ℝ} {p : Pt} {m : ℝ} (h0 : cub c p = 0)
    (h1 : gx c p + m * gy c p = 0) {x11 x12 x21 x22 x31 x32 R1 R2 R3 C1 C2 : Pt}
    (r11 : lnf R1 x11 = 0) (r12 : lnf R1 x12 = 0) (r1p : lnf R1 p = 0)
    (r21 : lnf R2 x21 = 0) (r22 : lnf R2 x22 = 0) (r2p : lnf R2 p = 0)
    (r31 : lnf R3 x31 = 0) (r32 : lnf R3 x32 = 0) {μ : ℝ} (hμ : R3.1 = μ)
    (ha0 : gx c x31 + μ * gy c x31 = 0) (hC1μ : C1.1 ≠ μ) (hx3 : x31 = x32)
    (c11 : lnf C1 x11 = 0) (c21 : lnf C1 x21 = 0) (c31 : lnf C1 x31 = 0)
    (c12 : lnf C2 x12 = 0) (c22 : lnf C2 x22 = 0) (c32 : lnf C2 x32 = 0)
    (d11 : x11.1 ≠ x21.1) (d12 : x11.1 ≠ x31.1) (d13 : x21.1 ≠ x31.1)
    (d21 : x12.1 ≠ x22.1) (d22 : x12.1 ≠ x32.1) (d23 : x22.1 ≠ x32.1)
    (n12 : lnf C1 x12 ≠ 0) (n22 : lnf C1 x22 ≠ 0)
    (np1 : lnf C1 p ≠ 0) (np2 : lnf C2 p ≠ 0)
    (f11 : cub c x11 = 0) (f12 : cub c x12 = 0) (f21 : cub c x21 = 0) (f22 : cub c x22 = 0)
    (f31 : cub c x31 = 0) (f32 : cub c x32 = 0) :
    ∃ l : ℝ, ∀ s : ℝ, cub c (p.1 + s, p.2 + s * m) =
      l * (lnf R1 (p.1 + s, p.2 + s * m) * (lnf R2 (p.1 + s, p.2 + s * m) *
        lnf R3 (p.1 + s, p.2 + s * m))) := by
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := exists_point C1 x11.1 x21.1 x31.1
  have aux : ∀ {R a b : Pt}, lnf R a = 0 → lnf R b = 0 → lnf C1 a = 0 → lnf C1 b ≠ 0 →
      a.1 ≠ z.1 → lnf R z ≠ 0 := by
    intro R a b h1 h2 h3 h4 h5 h6
    refine h4 ?_
    simp only [lnf] at *
    have e : (R.1 - C1.1) * (a.1 - z.1) = 0 := by linear_combination h3 - h1 - hz + h6
    have e1 : R.1 = C1.1 := sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 h5))
    have e2 : R.2 = C1.2 := by rw [e1] at h6; linarith
    rw [e1, e2] at h2; linarith
  have hR1 := aux r11 r12 c11 n12 hz1
  have hR2 := aux r21 r22 c21 n22 hz2
  have hR3 : lnf R3 z ≠ 0 := by
    intro h
    have e1 : (R3.1 - C1.1) * (x31.1 - z.1) = 0 := by
      simp only [lnf] at c31 hz r31 h; linear_combination c31 - r31 - hz + h
    exact hC1μ (by
      rw [← hμ]
      exact (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right (sub_ne_zero.2 hz3))).symm)
  set r : Pt → ℝ := fun p => lnf R1 p * (lnf R2 p * lnf R3 p) with hr
  have hrc : IsCub r := (isLin_lnf R1).mul_quad ((isLin_lnf R2).mul (isLin_lnf R3))
  have hrz : r z ≠ 0 := mul_ne_zero hR1 (mul_ne_zero hR2 hR3)
  set lam := cub c z / r z with hlam
  set g : Pt → ℝ := fun p => cub c p - lam * r p with hg
  have hgc : IsCub g := (show IsCub (cub c) from ⟨c, fun _ => rfl⟩).sub_smul hrc _
  have g0 : ∀ p, cub c p = 0 → r p = 0 → g p = 0 := fun p h1 h2 => by simp [hg, h1, h2]
  have hgz : g z = 0 := by simp only [hg, hlam]; rw [div_mul_cancel₀ _ hrz, sub_self]
  have q11 := g0 x11 f11 (by simp [hr, r11])
  have q12 := g0 x12 f12 (by simp [hr, r12])
  have q21 := g0 x21 f21 (by simp [hr, r21])
  have q22 := g0 x22 f22 (by simp [hr, r22])
  have q31 := g0 x31 f31 (by simp [hr, r31])
  have q32 := g0 x32 f32 (by simp [hr, r32])
  obtain ⟨h, hh, e1⟩ := hgc.of_line d11 d12 d13 hz1 hz2 hz3 c11 c21 c31 hz q11 q21 q31 hgz
  have p12 : h x12 = 0 := by rw [e1] at q12; exact (mul_eq_zero.1 q12).resolve_left n12
  have p22 : h x22 = 0 := by rw [e1] at q22; exact (mul_eq_zero.1 q22).resolve_left n22
  have p32 : h x32 = 0 := by
    rw [← hx3]
    obtain ⟨hq, ⟨w, hw⟩, -⟩ : ∃ _ : True, IsQuad h ∧ True := ⟨trivial, hh, trivial⟩
    have hgl : ∀ t : ℝ, g (x31.1 + t, x31.2 + t * μ) = t ^ 2 * (s2 c x31 μ + t * s3 c μ) := by
      intro t
      have h3 : lnf R3 (x31.1 + t, x31.2 + t * μ) = 0 := by rw [lnf_line, r31, hμ]; ring
      simp only [hg, hr, h3, mul_zero, sub_zero]
      rw [cub_line, f31, ha0]; ring
    have hgl' : ∀ t : ℝ, g (x31.1 + t, x31.2 + t * μ) = t * (μ - C1.1) *
        (h x31 + t * (w 1 + w 2 * μ + 2 * w 3 * x31.1 + w 4 * (x31.2 + μ * x31.1) +
          2 * w 5 * μ * x31.2) + t ^ 2 * (w 3 + w 4 * μ + w 5 * μ ^ 2)) := by
      intro t
      rw [e1, lnf_line, c31, hw, hw]
      simp only [quad]; ring
    have e : ∀ t : ℝ, t ≠ 0 → (μ - C1.1) * h x31 +
        ((μ - C1.1) * (w 1 + w 2 * μ + 2 * w 3 * x31.1 + w 4 * (x31.2 + μ * x31.1) +
          2 * w 5 * μ * x31.2) - s2 c x31 μ) * t +
        ((μ - C1.1) * (w 3 + w 4 * μ + w 5 * μ ^ 2) - s3 c μ) * t ^ 2 = 0 := by
      intro t ht
      have := (hgl t).symm.trans (hgl' t)
      have : t * ((μ - C1.1) * h x31 +
          ((μ - C1.1) * (w 1 + w 2 * μ + 2 * w 3 * x31.1 + w 4 * (x31.2 + μ * x31.1) +
            2 * w 5 * μ * x31.2) - s2 c x31 μ) * t +
          ((μ - C1.1) * (w 3 + w 4 * μ + w 5 * μ ^ 2) - s3 c μ) * t ^ 2) = 0 := by
        linear_combination -this
      exact (mul_eq_zero.1 this).resolve_left ht
    obtain ⟨h1, -, -⟩ := poly2_zero (x := 1) (y := -1) (z := 2) (by norm_num) (by norm_num)
      (by norm_num) (e 1 one_ne_zero) (e (-1) (by norm_num)) (e 2 two_ne_zero)
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm hC1μ))
  obtain ⟨k, ⟨κ, hκ⟩, e2⟩ := hh.of_line d21 d22 d23 c12 c22 c32 p12 p22 p32
  have hky : ∀ s : ℝ, k (p.1 + s, p.2 + s * m) = k p + s * (κ 1 + κ 2 * m) := by
    intro s; rw [hκ, hκ]; simp only [lin]; ring
  set Φ0 := s2 c p m - lam * ((m - R1.1) * (m - R2.1) * lnf R3 p) with hΦ0
  set Φ1 := s3 c m - lam * ((m - R1.1) * (m - R2.1) * (m - R3.1)) with hΦ1
  have hgy : ∀ s : ℝ, g (p.1 + s, p.2 + s * m) = s ^ 2 * (Φ0 + s * Φ1) := by
    intro s
    simp only [hg, hr]
    rw [cub_line, h0, h1, lnf_line R1, lnf_line R2, lnf_line R3, r1p, r2p, hΦ0, hΦ1]
    ring
  have hgy' : ∀ s : ℝ, g (p.1 + s, p.2 + s * m) = (lnf C1 p + s * (m - C1.1)) *
      ((lnf C2 p + s * (m - C2.1)) * (k p + s * (κ 1 + κ 2 * m))) := by
    intro s
    rw [e1, e2, lnf_line C1, lnf_line C2, hky]
  have k0 : k p = 0 := by
    have e := (hgy 0).symm.trans (hgy' 0)
    have e' : lnf C1 p * (lnf C2 p * k p) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e').resolve_left np1)).resolve_left np2
  have k1 : κ 1 + κ 2 * m = 0 := by
    have e : ∀ s : ℝ, s ≠ 0 → lnf C1 p * lnf C2 p * (κ 1 + κ 2 * m) +
        ((lnf C1 p * (m - C2.1) + (m - C1.1) * lnf C2 p) * (κ 1 + κ 2 * m) - Φ0) * s +
        ((m - C1.1) * (m - C2.1) * (κ 1 + κ 2 * m) - Φ1) * s ^ 2 = 0 := by
      intro s hs
      have e := (hgy s).symm.trans (hgy' s)
      rw [k0] at e
      have : s * (lnf C1 p * lnf C2 p * (κ 1 + κ 2 * m) +
          ((lnf C1 p * (m - C2.1) + (m - C1.1) * lnf C2 p) * (κ 1 + κ 2 * m) - Φ0) * s +
          ((m - C1.1) * (m - C2.1) * (κ 1 + κ 2 * m) - Φ1) * s ^ 2) = 0 := by
        linear_combination -e
      exact (mul_eq_zero.1 this).resolve_left hs
    obtain ⟨h1, -, -⟩ := poly2_zero (x := 1) (y := -1) (z := 2) (by norm_num) (by norm_num)
      (by norm_num) (e 1 one_ne_zero) (e (-1) (by norm_num)) (e 2 two_ne_zero)
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero np1 np2)
  refine ⟨lam, fun s => ?_⟩
  have e := hgy' s
  rw [k0, k1] at e
  have : g (p.1 + s, p.2 + s * m) = 0 := by rw [e]; ring
  simp only [hg, hr] at this
  linarith

/-!
## Collinear triples on an irreducible cubic
-/

/-- The line `p q` holds exactly three points of `P`, all on the cubic `c`. -/
private def Good3 (P : Finset Pt) (c : Fin 10 → ℝ) (p q : Pt) : Prop :=
  q ∈ P ∧ q ≠ p ∧ (ptsOn P (ln p q)).card = 3 ∧ ∀ x ∈ ptsOn P (ln p q), cub c x = 0

/-- The points of `P` on the cubic `c`. -/
private noncomputable def onC (P : Finset Pt) (c : Fin 10 → ℝ) : Finset Pt := by
  classical exact P.filter fun x => cub c x = 0

private theorem mem_onC {P : Finset Pt} {c : Fin 10 → ℝ} {x : Pt} :
    x ∈ onC P c ↔ x ∈ P ∧ cub c x = 0 := by
  classical simp [onC]

/-- Four points with distinct abscissas on a line are never on an irreducible cubic. -/
private theorem card_line_cubic' {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) {S : Finset Pt}
    (hS : Set.InjOn Prod.fst (S : Set Pt)) (h : ∀ a ∈ S, cub c a = 0) {v : Pt}
    (hv : ∀ a ∈ S, ht a v.1 = v.2) : S.card ≤ 3 :=
  card_line_cubic hS hc0 hc subset_rfl h hv

/-- Distinct points of a line have distinct abscissas. -/
private theorem injOn_line {S : Finset Pt} {v : Pt} (hv : ∀ a ∈ S, ht a v.1 = v.2) :
    Set.InjOn Prod.fst (S : Set Pt) := fun a ha b hb e =>
  Prod.ext e (by
    have h1 := hv a ha
    have h2 := hv b hb
    unfold ht at h1 h2
    rw [e] at h1; linarith)

open Classical in
/-- All but `18 * k` points of the cubic make a good pair with a point `p` of the cubic. -/
private theorem card_bad3 {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {p : Pt} (hp : p ∈ P) {k : ℕ} (hk : Covered P p k) :
    ((onC P c).filter fun q => q ≠ p ∧ ¬ Good3 P c p q).card ≤ 18 * k := by
  obtain ⟨lab, h1, h2⟩ := hk
  set S := (onC P c).filter fun q => q ≠ p ∧ ¬ Good3 P c p q with hS
  have hSP : ∀ q ∈ S, q ∈ P ∧ cub c q = 0 ∧ q ≠ p ∧ ¬ Good3 P c p q := fun q hq => by
    obtain ⟨h, h'⟩ := Finset.mem_filter.1 hq
    exact ⟨(mem_onC.1 h).1, (mem_onC.1 h).2, h'⟩
  have hV : ∀ q ∈ S, ln p q ∈ verts P := fun q hq =>
    ln_mem_verts hP hp (hSP q hq).1 (hSP q hq).2.2.1.symm
  have hx : ∀ q ∈ S, p.1 ≠ q.1 := fun q hq => hP.ne hp (hSP q hq).1 (hSP q hq).2.2.1.symm
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun q => lab (ln p q))
    (t := Finset.range k) (fun q hq => Finset.mem_range.2 (h1 _ (hV q hq) (ht_ln_left _ _))) 18
    (fun i _ => ?_) |>.trans (by rw [Finset.card_range, mul_comm])
  set F := S.filter fun q => lab (ln p q) = i with hF
  have hFS : ∀ q ∈ F, q ∈ S ∧ lab (ln p q) = i := fun q hq => Finset.mem_filter.1 hq
  rcases h2 i with h3 | ⟨d, hd0, hdp, h3⟩
  · by_contra hlt
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
    have hl : ∀ q ∈ F, ln p q = ln p a := fun q hq =>
      h3 _ (hV q (hFS q hq).1) (ht_ln_left _ _) (hFS q hq).2 _ (hV a (hFS a ha).1)
        (ht_ln_left _ _) (hFS a ha).2
    have hon : ∀ q ∈ F, ht q (ln p a).1 = (ln p a).2 := fun q hq => by
      rw [← hl q hq]; exact ht_ln_right (hx q (hFS q hq).1)
    have := card_line_cubic hP hc0 hc (S := F) (fun q hq => (hSP q (hFS q hq).1).1)
      (fun q hq => (hSP q (hFS q hq).1).2.1) hon
    omega
  · by_contra hlt
    have hon : ∀ q ∈ F, cub d q = 0 := fun q hq =>
      (h3 _ (hV q (hFS q hq).1) (ht_ln_left _ _) (hFS q hq).2).2 q
        (mem_ptsOn.2 ⟨(hSP q (hFS q hq).1).1, ht_ln_right (hx q (hFS q hq).1)⟩)
    rcases bezout hc0 (d := d) (S := F) (hP.subset fun q hq => (hSP q (hFS q hq).1).1)
      (fun q hq => ⟨(hSP q (hFS q hq).1).2.1, hon q hq⟩) (by omega) with ⟨t, ht⟩ | hr
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
      obtain ⟨hS1, hS2⟩ := hFS a ha
      obtain ⟨c3, h4⟩ := h3 _ (hV a hS1) (ht_ln_left _ _) hS2
      have ht0 : t ≠ 0 := fun h => hd0 (cub_eq_zero fun p => by rw [ht, h, zero_mul])
      refine (hSP a hS1).2.2.2 ⟨(hSP a hS1).1, (hSP a hS1).2.2.1, c3, fun x hx' => ?_⟩
      have := h4 x hx'
      rw [ht] at this
      exact (mul_eq_zero.1 this).resolve_left ht0
    · exact hc hr

private theorem Good3.third {P : Finset Pt} {c : Fin 10 → ℝ} {p q : Pt} (hp : p ∈ P)
    (h : Good3 P c p q)
    (hx : p.1 ≠ q.1) :
    ∃ r ∈ P, r ≠ p ∧ r ≠ q ∧ ht r (ln p q).1 = (ln p q).2 ∧ cub c r = 0 ∧
      ∀ z ∈ P, ht z (ln p q).1 = (ln p q).2 → z = p ∨ z = q ∨ z = r := by
  obtain ⟨hq, hqp, h3, h4⟩ := h
  obtain ⟨r, hr, hrp, hrq, h5⟩ := exists_third h3 (mem_ptsOn.2 ⟨hp, ht_ln_left p q⟩)
    (mem_ptsOn.2 ⟨hq, ht_ln_right hx⟩) hqp.symm
  exact ⟨r, (mem_ptsOn.1 hr).1, hrp, hrq, (mem_ptsOn.1 hr).2, h4 r hr,
    fun z hz h => h5 z (mem_ptsOn.2 ⟨hz, h⟩)⟩

/-- The slope of the tangent at `p`. -/
private noncomputable def tslope (c : Fin 10 → ℝ) (p : Pt) : ℝ := -gx c p / gy c p

/-- The parameter of the second point of the tangent at `p` on the cubic. -/
private noncomputable def tpar (c : Fin 10 → ℝ) (p : Pt) : ℝ :=
  -s2 c p (tslope c p) / s3 c (tslope c p)

/-- The second point of the tangent at `p` on the cubic. -/
private noncomputable def xpt (c : Fin 10 → ℝ) (p : Pt) : Pt :=
  (p.1 + tpar c p, p.2 + tpar c p * tslope c p)

/-- A point of the cubic with a non-vertical tangent, that is not a flex, and whose tangent is not
an asymptotic direction. -/
private def Nice (c : Fin 10 → ℝ) (p : Pt) : Prop :=
  cub c p = 0 ∧ gy c p ≠ 0 ∧ s2 c p (tslope c p) ≠ 0 ∧ s3 c (tslope c p) ≠ 0

private theorem Nice.tangent {c : Fin 10 → ℝ} {p : Pt} (h : Nice c p) :
    gx c p + tslope c p * gy c p = 0 := by
  unfold tslope; field_simp [h.2.1]; ring

private theorem Nice.on_tangent {c : Fin 10 → ℝ} {p : Pt} (h : Nice c p) (s : ℝ) :
    cub c (p.1 + s, p.2 + s * tslope c p) = s ^ 2 * s3 c (tslope c p) * (s - tpar c p) := by
  rw [cub_line, h.1, h.tangent, tpar]
  field_simp [h.2.2.2]
  ring

private theorem Nice.xpt_on {c : Fin 10 → ℝ} {p : Pt} (h : Nice c p) : cub c (xpt c p) = 0 := by
  rw [xpt, h.on_tangent]; ring

private theorem Nice.tpar_ne {c : Fin 10 → ℝ} {p : Pt} (h : Nice c p) : tpar c p ≠ 0 := by
  rw [tpar]
  exact div_ne_zero (neg_ne_zero.2 h.2.2.1) h.2.2.2

/-- The conclusion of the tangent grid at a nice point. -/
private theorem Nice.grid_end {c : Fin 10 → ℝ} {p : Pt} (h : Nice c p) {R1 R2 R3 : Pt} {l : ℝ}
    (r1p : lnf R1 p = 0) (r2p : lnf R2 p = 0)
    (hl : ∀ s : ℝ, cub c (p.1 + s, p.2 + s * tslope c p) =
      l * (lnf R1 (p.1 + s, p.2 + s * tslope c p) * (lnf R2 (p.1 + s, p.2 + s * tslope c p) *
        lnf R3 (p.1 + s, p.2 + s * tslope c p)))) :
    lnf R3 p ≠ 0 ∧ lnf R3 (xpt c p) = 0 := by
  set m := tslope c p
  have e : ∀ s : ℝ, s ≠ 0 → (s2 c p m - l * (m - R1.1) * (m - R2.1) * lnf R3 p) +
      (s3 c m - l * (m - R1.1) * (m - R2.1) * (m - R3.1)) * s = 0 := by
    intro s hs
    have e1 := hl s
    rw [cub_line, h.1, h.tangent, lnf_line R1, lnf_line R2, lnf_line R3, r1p, r2p] at e1
    have : s ^ 2 * ((s2 c p m - l * (m - R1.1) * (m - R2.1) * lnf R3 p) +
        (s3 c m - l * (m - R1.1) * (m - R2.1) * (m - R3.1)) * s) = 0 := by
      linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hs)
  obtain ⟨a1, a2⟩ := poly1_zero (x := 1) (y := 2) (by norm_num) (e 1 one_ne_zero) (e 2 two_ne_zero)
  have hne : l * (m - R1.1) * (m - R2.1) ≠ 0 := by
    intro h0
    have : s3 c m = 0 := by linear_combination a2 + (m - R3.1) * h0
    exact h.2.2.2 this
  refine ⟨fun h3 => h.2.2.1 (by linear_combination a1 + l * (m - R1.1) * (m - R2.1) * h3), ?_⟩
  have h4 : l * (m - R1.1) * (m - R2.1) * lnf R3 (xpt c p) = 0 := by
    rw [xpt, lnf_line]
    have : s2 c p m + tpar c p * s3 c m = 0 := by
      rw [tpar]; field_simp [h.2.2.2]; ring
    linear_combination -a1 - tpar c p * a2 + this
  exact (mul_eq_zero.1 h4).resolve_left hne

/-!
## The second point of a tangent lies on lines through pairs of points
-/

/-- A line through three points `p`, `x`, `y` of `P`, with no other point of `P`. -/
private def Tri (P : Finset Pt) (p x y : Pt) : Prop :=
  p ∈ P ∧ x ∈ P ∧ y ∈ P ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ ht y (ln p x).1 = (ln p x).2 ∧
    ∀ z ∈ P, ht z (ln p x).1 = (ln p x).2 → z = p ∨ z = x ∨ z = y

private theorem Tri.on_mid {P : Finset Pt} (hP : Gen P) {p x y : Pt} (h : Tri P p x y) :
    ht x (ln p x).1 = (ln p x).2 := ht_ln_right (hP.ne h.1 h.2.1 h.2.2.2.1.symm)

/-- If a point `z` of `P` lies on the line of `p x` and is not one of the three, contradiction. -/
private theorem Tri.mem {P : Finset Pt} {p x y z : Pt} (h : Tri P p x y) (hz : z ∈ P)
    (hzl : ht z (ln p x).1 = (ln p x).2) : z = p ∨ z = x ∨ z = y := h.2.2.2.2.2.2.2 z hz hzl

/-- The facts about the configuration that hold automatically. -/
private structure Cfg (P : Finset Pt) (p q q' a a' s s' : Pt) : Prop where
  T1 : Tri P p q q'
  T2 : Tri P p a a'
  T3 : Tri P q a s
  T4 : Tri P q' a' s'
  aq : a ≠ q
  aq' : a ≠ q'
  a'q' : a' ≠ q'

namespace Cfg

variable {P : Finset Pt} {p q q' a a' s s' : Pt}

private theorem F1 (h : Cfg P p q q' a a' s s') : ¬ ht a (ln p q).1 = (ln p q).2 := fun e => by
  rcases h.T1.mem h.T2.2.1 e with e | e | e
  exacts [h.T2.2.2.2.1 e, h.aq e, h.aq' e]

private theorem F2 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht q (ln p a).1 =
    (ln p a).2 := fun e =>
  h.F1 (by
    rw [meet hP h.T1.1 h.T1.2.1 h.T1.2.2.2.1.symm (ht_ln_left p q) (h.T1.on_mid hP)
      (ht_ln_left p a) e]
    exact h.T2.on_mid hP)

private theorem F3 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht q' (ln p a).1 =
    (ln p a).2 := fun e =>
  h.F1 (by
    rw [meet hP h.T1.1 h.T1.2.2.1 h.T1.2.2.2.2.1.symm (ht_ln_left p q) h.T1.2.2.2.2.2.2.1
      (ht_ln_left p a) e]
    exact h.T2.on_mid hP)

private theorem F4 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht q' (ln q a).1 =
    (ln q a).2 := fun e =>
  h.F1 (by
    rw [meet hP h.T1.2.1 h.T1.2.2.1 h.T1.2.2.2.2.2.1 (h.T1.on_mid hP)
      h.T1.2.2.2.2.2.2.1 (ht_ln_left q a) e]
    exact h.T3.on_mid hP)

private theorem F5 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht a' (ln q a).1 =
    (ln q a).2 := fun e =>
  h.F2 hP (by
    rw [meet hP h.T2.2.1 h.T2.2.2.1 h.T2.2.2.2.2.2.1 (h.T2.on_mid hP)
      h.T2.2.2.2.2.2.2.1 (h.T3.on_mid hP) e]
    exact (ht_ln_left q a))

private theorem F6 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht p (ln q a).1 =
    (ln q a).2 := fun e =>
  h.F1 (by
    rw [meet hP h.T1.1 h.T1.2.1 h.T1.2.2.2.1.symm (ht_ln_left p q) (h.T1.on_mid hP)
      e (ht_ln_left q a)]
    exact h.T3.on_mid hP)

private theorem a'ne_q (hP : Gen P) (h : Cfg P p q q' a a' s s') : a' ≠ q := fun e =>
  h.F2 hP (e ▸ h.T2.2.2.2.2.2.2.1)

private theorem F7 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht p (ln q' a').1 = (ln q' a').2 :=
  fun e => by
  have hl := meet hP h.T1.1 h.T1.2.2.1 h.T1.2.2.2.2.1.symm (ht_ln_left p q)
    h.T1.2.2.2.2.2.2.1 e (ht_ln_left q' a')
  have := h.T4.on_mid hP
  rw [← hl] at this
  rcases h.T1.mem h.T2.2.2.1 this with e | e | e
  exacts [h.T2.2.2.2.2.1 e, h.a'ne_q hP e, h.a'q' e]

private theorem F8 (hP : Gen P) (h : Cfg P p q q' a a' s s') (hss : s ≠ s') :
    ¬ ht s' (ln q a).1 = (ln q a).2 := fun e => by
  rcases h.T3.mem h.T4.2.2.1 e with e | e | e
  · -- `s' = q`
    have hl := meet hP h.T1.2.1 h.T1.2.2.1 h.T1.2.2.2.2.2.1 (h.T1.on_mid hP)
      h.T1.2.2.2.2.2.2.1 (e ▸ h.T4.2.2.2.2.2.2.1) (ht_ln_left q' a')
    have := h.T4.on_mid hP
    rw [← hl] at this
    rcases h.T1.mem h.T2.2.2.1 this with e | e | e
    exacts [h.T2.2.2.2.2.1 e, h.a'ne_q hP e, h.a'q' e]
  · -- `s' = a`
    have hl := meet hP h.T2.2.1 h.T2.2.2.1 h.T2.2.2.2.2.2.1 (h.T2.on_mid hP)
      h.T2.2.2.2.2.2.2.1 (e ▸ h.T4.2.2.2.2.2.2.1) (h.T4.on_mid hP)
    exact h.F3 hP (hl.symm ▸ (ht_ln_left q' a'))
  · exact hss e.symm

private theorem F9 (hP : Gen P) (h : Cfg P p q q' a a' s s') : ¬ ht s (ln p a).1 =
    (ln p a).2 := fun e =>
  h.F2 hP (by
    rw [meet hP h.T3.2.1 h.T3.2.2.1 h.T3.2.2.2.2.2.1 (h.T2.on_mid hP) e
      (h.T3.on_mid hP) h.T3.2.2.2.2.2.2.1]
    exact (ht_ln_left q a))

end Cfg

private theorem lnf_ne {v x : Pt} (h : ¬ ht x v.1 = v.2) : lnf v x ≠ 0 := fun e => h
    (lnf_eq_zero.1 e)

/-- When `s ≠ s'`, the second point of the tangent at `p` lies on the line `s s'`. -/
private theorem xpt_on_line {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} {p q q' a a' s s' : Pt}
    (hN : Nice c p) (h : Cfg P p q q' a a' s s') (hss : s ≠ s')
    (fq : cub c q = 0) (fq' : cub c q' = 0) (fa : cub c a = 0) (fa' : cub c a' = 0)
    (fs : cub c s = 0) (fs' : cub c s' = 0) :
    ht (xpt c p) (ln s s').1 = (ln s s').2 := by
  have T1 := h.T1
  have T2 := h.T2
  have T3 := h.T3
  have T4 := h.T4
  have hx : ∀ {x y : Pt}, x ∈ P → y ∈ P → x ≠ y → x.1 ≠ y.1 := fun h1 h2 h3 => hP.ne h1 h2 h3
  obtain ⟨l, hl⟩ := tangent_grid hN.1 hN.tangent (R1 := ln p q) (R2 := ln p a) (R3 := ln s s')
    (C1 := ln q a) (C2 := ln q' a') (x11 := q) (x12 := q') (x21 := a) (x22 := a') (x31 := s)
    (x32 := s') (lnf_eq_zero.2 (T1.on_mid hP)) (lnf_eq_zero.2 T1.2.2.2.2.2.2.1)
    (lnf_ln_left _ _) (lnf_eq_zero.2 (T2.on_mid hP)) (lnf_eq_zero.2 T2.2.2.2.2.2.2.1)
    (lnf_ln_left _ _) (lnf_ln_left _ _) (lnf_ln_right (hx T3.2.2.1 T4.2.2.1 hss))
    (lnf_ln_left _ _) (lnf_eq_zero.2 (T3.on_mid hP)) (lnf_eq_zero.2 T3.2.2.2.2.2.2.1)
    (lnf_ln_left _ _) (lnf_eq_zero.2 (T4.on_mid hP)) (lnf_eq_zero.2 T4.2.2.2.2.2.2.1)
    (hx T1.2.1 T2.2.1 h.aq.symm) (hx T1.2.1 T3.2.2.1 T3.2.2.2.2.1.symm)
    (hx T2.2.1 T3.2.2.1 T3.2.2.2.2.2.1)
    (hx T1.2.2.1 T2.2.2.1 h.a'q'.symm) (hx T1.2.2.1 T4.2.2.1 T4.2.2.2.2.1.symm)
    (hx T2.2.2.1 T4.2.2.1 T4.2.2.2.2.2.1)
    (lnf_ne (h.F4 hP)) (lnf_ne (h.F5 hP)) (lnf_ne (h.F8 hP hss)) (lnf_ne (h.F6 hP))
    (lnf_ne (h.F7 hP)) fq fq' fa fa' fs fs'
  exact lnf_eq_zero.1 (hN.grid_end (lnf_ln_left _ _) (lnf_ln_left _ _) hl).2

/-- The tangent at `a` as a line. -/
private noncomputable def tline (c : Fin 10 → ℝ) (a : Pt) : Pt :=
    (tslope c a, a.2 - tslope c a * a.1)

/-- When `s = s'`, the tangent at `a` passes through the second point of the tangent at `q'`. -/
private theorem xpt_on_tangent {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {p q q' a a' s s' : Pt} (hN : Nice c q') (ha : gy c a ≠ 0)
    (h : Cfg P p q q' a a' s s') (hss : s = s')
    (fp : cub c p = 0) (fq : cub c q = 0) (fa : cub c a = 0)
    (fa' : cub c a' = 0) (fs : cub c s = 0) :
    ht (xpt c q') (tline c a).1 = (tline c a).2 := by
  subst hss
  have T1 := h.T1
  have T2 := h.T2
  have T3 := h.T3
  have T4 := h.T4
  have hx : ∀ {x y : Pt}, x ∈ P → y ∈ P → x ≠ y → x.1 ≠ y.1 := fun h1 h2 h3 => hP.ne h1 h2 h3
  have ha0 : gx c a + tslope c a * gy c a = 0 := by unfold tslope; field_simp; ring
  have r3 : lnf (tline c a) a = 0 := by simp only [lnf, tline]; ring
  have hC1 : (ln p a).1 ≠ tslope c a := by
    intro e
    set μ := tslope c a
    have on : ∀ x, ht x (ln p a).1 = (ln p a).2 →
      x = (a.1 + (x.1 - a.1), a.2 + (x.1 - a.1) * μ) := by
      intro x hx'
      have h2 := T2.on_mid hP
      unfold ht at hx' h2
      rw [e] at hx' h2
      ext
      · simp
      · simp only; linarith
    have e1 : ∀ x, ht x (ln p a).1 = (ln p a).2 → cub c x = 0 → x ≠ a →
        s2 c a μ + (x.1 - a.1) * s3 c μ = 0 := by
      intro x hx' hc' hxa
      have hxa' : x.1 - a.1 ≠ 0 := sub_ne_zero.2 (fun e' => hxa (by
        have := on x hx'; rw [this]; ext <;> simp [e']))
      have := cub_line c a μ (x.1 - a.1)
      rw [← on x hx', hc', fa, ha0] at this
      have : (x.1 - a.1) ^ 2 * (s2 c a μ + (x.1 - a.1) * s3 c μ) = 0 := by linear_combination -this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hxa')
    have k1 := e1 p (ht_ln_left p a) fp T2.2.2.2.1.symm
    have k2 := e1 a' T2.2.2.2.2.2.2.1 fa' T2.2.2.2.2.2.1.symm
    have hpa : p.1 ≠ a'.1 := hx T2.1 T2.2.2.1 T2.2.2.2.2.1.symm
    obtain ⟨z1, z2⟩ : s3 c μ = 0 ∧ s2 c a μ = 0 := by
      have : (p.1 - a'.1) * s3 c μ = 0 := by linear_combination k1 - k2
      have h3 := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hpa)
      exact ⟨h3, by rw [h3] at k1; linarith⟩
    exact not_line hc0 hc fa ha0 z2 z1
  obtain ⟨l, hl⟩ := tangent_grid2 hN.1 hN.tangent (R1 := ln q' p) (R2 := ln q' a')
    (R3 := tline c a) (C1 := ln p a) (C2 := ln q a) (x11 := p) (x12 := q) (x21 := a') (x22 := s)
    (x31 := a) (x32 := a) (lnf_ln_right (hx T1.2.2.1 T1.1 T1.2.2.2.2.1))
    (by
      have e : ln p q = ln q' p :=
        eq_ln (hx T1.2.2.1 T1.1 T1.2.2.2.2.1) T1.2.2.2.2.2.2.1 (ht_ln_left p q)
      exact lnf_eq_zero.2 (e ▸ T1.on_mid hP))
    (lnf_ln_left _ _) (lnf_eq_zero.2 (T4.on_mid hP)) (lnf_eq_zero.2 T4.2.2.2.2.2.2.1)
    (lnf_ln_left _ _) r3 r3 rfl ha0 hC1 rfl
    (lnf_ln_left _ _) (lnf_eq_zero.2 T2.2.2.2.2.2.2.1) (lnf_eq_zero.2 (T2.on_mid hP))
    (lnf_ln_left _ _) (lnf_eq_zero.2 T3.2.2.2.2.2.2.1) (lnf_eq_zero.2 (T3.on_mid hP))
    (hx T2.1 T2.2.2.1 T2.2.2.2.2.1.symm) (hx T2.1 T2.2.1 T2.2.2.2.1.symm)
    (hx T2.2.2.1 T2.2.1 T2.2.2.2.2.2.1.symm)
    (hx T1.2.1 T3.2.2.1 T3.2.2.2.2.1.symm) (hx T1.2.1 T2.2.1 h.aq.symm)
    (hx T3.2.2.1 T2.2.1 T3.2.2.2.2.2.1.symm)
    (lnf_ne (h.F2 hP)) (lnf_ne (h.F9 hP)) (lnf_ne (h.F3 hP)) (lnf_ne (h.F4 hP))
    fp fq fa' fs fa fa
  exact lnf_eq_zero.1 (hN.grid_end (lnf_ln_left _ _) (lnf_ln_left _ _) hl).2

/-!
## Point sets covered by cubics
-/

/-- All points of `P` lie on one non-vertical line. -/
private def OnLine (P : Finset Pt) : Prop := ∃ v : Pt, ∀ x ∈ P, ht x v.1 = v.2

/-- A set of points of degree at most two with no three points on a line. -/
private def ConicSet (P A : Finset Pt) : Prop :=
  A ⊆ P ∧ (∀ v, (ptsOn A v).card ≤ 2) ∧ ∃ q : Fin 6 → ℝ, q ≠ 0 ∧ (∀ a ∈ A, quad q a = 0) ∧
    ∀ a ∈ P, quad q a = 0 → a ∈ A

/-- The hypotheses shared by the three cases. -/
private def Few (P : Finset Pt) (k : Pt → ℕ) : Prop :=
  Gen P ∧ 2 * (ordl P).card < P.card ∧ (∀ p ∈ P, Covered P p (k p)) ∧
    ∑ p ∈ P, k p ≤ 6085 * P.card

/-- The zero set of a nonzero affine function holds at most the points of one line, and one more
point. -/
private theorem card_lin_zero {P : Finset Pt} (hP : Gen P) {g : Pt → ℝ} (hg : IsLin g)
    (hg0 : ∃ x, g x ≠ 0) : ∃ w : Pt, (P.filter fun x => g x = 0).card ≤ (ptsOn P w).card + 1 := by
  classical
  obtain ⟨l, hl⟩ := hg
  by_cases h2 : l 2 = 0
  · refine ⟨0, ?_⟩
    have : (P.filter fun x => g x = 0).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
      rw [hl] at ha' hb'
      simp only [lin, h2, zero_mul, add_zero] at ha' hb'
      by_cases h1 : l 1 = 0
      · obtain ⟨x, hx⟩ := hg0
        exfalso; refine hx ?_
        rw [hl]; simp only [lin, h1, h2, zero_mul, add_zero]
        simpa [h1] using ha'
      · refine hP (by exact_mod_cast ha) (by exact_mod_cast hb) ?_
        have : l 1 * (a.1 - b.1) = 0 := by linear_combination ha' - hb'
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)
    omega
  · refine ⟨(-l 1 / l 2, -l 0 / l 2), Nat.le_succ_of_le (Finset.card_le_card fun x hx => ?_)⟩
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
    refine mem_ptsOn.2 ⟨hx, ?_⟩
    rw [hl] at hx'
    simp only [lin] at hx'
    unfold ht
    field_simp
    linear_combination hx'

private theorem exists_small_k {P : Finset Pt} {k : Pt → ℕ} (hne : P.Nonempty)
    (h : ∑ p ∈ P, k p ≤ 6085 * P.card) : ∃ p ∈ P, k p ≤ 6085 := by
  by_contra hc
  push Not at hc
  have : ∑ p ∈ P, 6086 ≤ ∑ p ∈ P, k p := Finset.sum_le_sum fun p hp => hc p hp
  rw [Finset.sum_const, smul_eq_mul] at this
  have := hne.card_pos
  omega

/-!
## Counting incidences over a full turn

At a crossing of `r` lines, each of the `r - 1` gaps between successive slopes is charged
to the next crossing involving either of its two lines. At infinity we resume the sweep from
the left, with the order reversed. Only the two extreme slopes can receive charges.
-/

private def NextIn (S : Finset ℝ) (s t : ℝ) : Prop :=
  (s < t ∧ ∀ u ∈ S, u ≤ s ∨ t ≤ u) ∨ (t < s ∧ ∀ u ∈ S, t ≤ u ∧ u ≤ s)

private theorem NextIn.mono {S T : Finset ℝ} {s t : ℝ} (h : NextIn S s t) (hT : T ⊆ S) :
    NextIn T s t := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · exact Or.inl ⟨h, fun u hu => e u (hT hu)⟩
  · exact Or.inr ⟨h, fun u hu => e u (hT hu)⟩

private theorem NextIn.unique {S : Finset ℝ} {s r t : ℝ} (hs : s ∈ S) (hr : r ∈ S)
    (h : NextIn S s t) (g : NextIn S r t) : s = r := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases g with ⟨g, f⟩ | ⟨g, f⟩ <;>
    specialize e r hr <;> specialize f s hs <;> grind

private theorem next_gap {P : Finset Pt} (hP : Gen P) (hL : ¬ OnLine P) {x y : Pt}
    (hx : x ∈ P) {s : ℝ} :
    ∃ t ∈ xs P x ∪ xs P y, NextIn (xs P x ∪ xs P y) s t := by
  classical
  let S := xs P x ∪ xs P y
  by_cases h : ∃ t ∈ S, s < t
  · have hne : (S.filter (s < ·)).Nonempty := by simpa [Finset.Nonempty] using h
    have ht := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    exact ⟨_, ht.1, Or.inl ⟨ht.2, fun u hu => or_iff_not_imp_left.2 fun h =>
      Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hu, lt_of_not_ge h⟩)⟩⟩
  push Not at h
  obtain ⟨u, hu, hus⟩ : ∃ u ∈ S, u < s := by
    by_contra! hn
    apply hL
    refine ⟨vt x s, fun z hz => ?_⟩
    rcases eq_or_ne z x with rfl | hzx
    · rfl
    have hzx' := hP.ne hz hx hzx
    have hm : slp z x ∈ S := Finset.mem_union_left _ ((mem_xs hP hx).2
      ⟨z, hz, hzx, ht_slp hzx'⟩)
    exact (ht_eq_iff hzx' s).2 (le_antisymm (hn _ hm) (h _ hm))
  have hne : S.Nonempty := ⟨u, hu⟩
  exact ⟨_, Finset.min'_mem _ hne, Or.inr ⟨(Finset.min'_le _ _ hu).trans_lt hus,
    fun t ht => ⟨Finset.min'_le _ _ ht, h t ht⟩⟩⟩

private theorem gap_sign {P : Finset Pt} (hP : Gen P) {x y z : Pt} (hy : y ∈ P) (hz : z ∈ P)
    {s t : ℝ} (hxy : x.1 ≠ y.1) (h1 : ht x s = ht y s) (h2 : ht z t = ht x t)
    (h : NextIn (xs P y) s t) :
    (s < t → 0 ≤ (z.1 - x.1) * (y.1 - x.1)) ∧
    (¬ s < t → (z.1 - x.1) * (y.1 - x.1) ≤ 0) := by
  have hst : s ≠ t := h.elim (fun e => e.1.ne) (fun e => e.1.ne')
  have hzy : z ≠ y := fun e => hst (((ht_eq_iff hxy s).1 h1).trans
    ((ht_eq_iff hxy t).1 (by rw [← h2, e])).symm)
  let u := slp z y
  have hu : ht z u = ht y u := ht_slp (hP.ne hz hy hzy)
  have hum := (mem_xs hP hy).2 ⟨z, hz, hzy, hu⟩
  have eq : (z.1 - x.1) * (y.1 - x.1) * (t - s)^2 = (z.1 - y.1)^2 * ((u - s) * (u - t)) := by
    have e1 : (z.1 - x.1) * (t - s) = (z.1 - y.1) * (u - s) := by
      unfold ht at h1 h2 hu
      linarith
    have e2 : (y.1 - x.1) * (t - s) = (z.1 - y.1) * (u - t) := by
      unfold ht at h1 h2 hu
      linarith
    linear_combination (y.1 - x.1) * (t - s) * e1 + (z.1 - y.1) * (u - s) * e2
  have hpos : 0 < (t - s)^2 := sq_pos_of_ne_zero (sub_ne_zero.2 hst.symm)
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · refine ⟨fun _ => nonneg_of_mul_nonneg_left ?_ hpos, fun hn => absurd h hn⟩
    rw [eq]
    apply mul_nonneg (sq_nonneg _)
    rcases e _ hum with l | l
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  · refine ⟨fun hn => absurd hn (not_lt.2 h.le), fun _ => nonpos_of_mul_nonpos_left ?_ hpos⟩
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (e _ hum).2) (sub_nonneg.2 (e _ hum).1))

private def Charge (P : Finset Pt) (i : Σ _ : Pt, ℝ) (v : Pt) (b : Bool) : Prop :=
  ∃ x ∈ P, ht x v.1 = v.2 ∧ i.2 ∈ xs P x ∧ NextIn (xs P x) i.2 v.1 ∧
    (∀ z ∈ P, ht z v.1 = v.2 → if b then z.1 ≤ x.1 else x.1 ≤ z.1) ∧
    (if (b = true ↔ i.2 < v.1) then x = i.1 else Up P i.2 i.1 x)

private theorem charge_unique {P : Finset Pt} (hP : Gen P) {i j : Σ _ : Pt, ℝ} {v : Pt} {b : Bool}
    (hi : i ∈ inc P) (hj : j ∈ inc P) (h : Charge P i v b) (g : Charge P j v b) : i = j := by
  obtain ⟨p, s⟩ := i
  obtain ⟨q, r⟩ := j
  obtain ⟨x, hx, hxv, hs, hn, he, hu⟩ := h
  obtain ⟨y, hy, hyv, hr, hm, hf, hw⟩ := g
  have e : x = y := by
    apply hP (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
    specialize he y hy hyv
    specialize hf x hx hxv
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at he hf <;> exact le_antisymm ‹_› ‹_›
  subst y
  have es : s = r := NextIn.unique hs hr hn hm
  subst r
  simp only at hu hw
  have ep : p = q := by
    by_cases hc : b = true ↔ s < v.1
    · simp only [hc, ↓reduceIte] at hu hw
      exact hu.symm.trans hw
    · simp only [hc, ↓reduceIte] at hu hw
      exact Up.injective hP (mem_inc.1 hi).1 (mem_inc.1 hj).1 hu hw
  subst q
  rfl

private theorem charge_exists {P : Finset Pt} (hP : Gen P) (hL : ¬ OnLine P) {p q : Pt}
    {s : ℝ} (hp : p ∈ P) (hs : s ∈ xs P p) (hu : Up P s p q) :
    ∃ v ∈ verts P, ∃ b, Charge P ⟨p, s⟩ v b := by
  classical
  obtain ⟨t, ht', h⟩ := next_gap hP hL hp (y := q) (s := s)
  have hq := hu.1
  have hqp := hu.2.2.1
  have hn := h.mono (Finset.subset_union_left (s₁ := xs P p) (s₂ := xs P q))
  have hm := h.mono (Finset.subset_union_right (s₁ := xs P p) (s₂ := xs P q))
  rcases Finset.mem_union.1 ht' with ht' | ht'
  · refine ⟨vt p t, vt_mem_verts hP hp ht', decide (s < t), p, hp, rfl, hs, hn, ?_, ?_⟩
    · intro z hz he
      have hh := gap_sign hP hq hz hqp.ne' hu.2.1.symm he hm
      simp only [decide_eq_true_eq]
      split
      · exact sub_nonpos.1 (nonpos_of_mul_nonneg_left (hh.1 ‹_›) (sub_neg.2 hqp))
      · exact sub_nonneg.1 (nonneg_of_mul_nonpos_left (hh.2 ‹_›) (sub_neg.2 hqp))
    · simp [vt]
  · have hs' := (mem_xs hP hq).2 ⟨p, hp, fun e => hqp.ne (congrArg Prod.fst e.symm), hu.2.1.symm⟩
    refine ⟨vt q t, vt_mem_verts hP hq ht', decide (¬ s < t), q, hq, rfl, hs', hm, ?_, ?_⟩
    · intro z hz he
      have hh := gap_sign hP hp hz hqp.ne hu.2.1 he hn
      simp only [decide_eq_true_eq]
      split
      · exact sub_nonpos.1 (nonpos_of_mul_nonpos_left (hh.2 ‹_›) (sub_pos.2 hqp))
      · exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (hh.1 (by tauto)) (sub_pos.2 hqp))
    · simp only [vt, decide_eq_true_eq]
      split
      · tauto
      · exact hu

/-- For a non-collinear set, the total number of point-line incidences is at most three
times the number of connecting lines. -/
private theorem incidence_bound {P : Finset Pt} (hP : Gen P) (hL : ¬ OnLine P) :
    (inc P).card ≤ 3 * (verts P).card := by
  classical
  have hc : (inc P).card ≤ ((verts P).disjSum (verts P ×ˢ (Finset.univ : Finset Bool))).card := by
    refine card_le_of_rel (fun i j => Sum.elim (fun v => vt i.1 i.2 = v ∧
      ∀ z ∈ P, ht z i.2 = ht i.1 i.2 → i.1.1 ≤ z.1) (fun k => Charge P i k.1 k.2) j) ?_ ?_
    · rintro ⟨p, s⟩ hi
      obtain ⟨hp, hs⟩ := mem_inc.1 hi
      by_cases he : ∀ z ∈ P, ht z s = ht p s → p.1 ≤ z.1
      · exact ⟨Sum.inl (vt p s), Finset.mem_disjSum.2 (Or.inl
          ⟨_, vt_mem_verts hP hp hs, rfl⟩), rfl, he⟩
      push Not at he
      obtain ⟨z, hz, h1, h2⟩ := he
      obtain ⟨q, hu⟩ := exists_up hz h1 h2
      obtain ⟨v, hv, b, hb⟩ := charge_exists hP hL hp hs hu
      exact ⟨Sum.inr (v, b), Finset.mem_disjSum.2 (Or.inr
        ⟨_, Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩), hb⟩
    · rintro ⟨p, s⟩ hp ⟨q, r⟩ hq (v | x) e f
      · simp only [Sum.elim_inl, vt] at e f
        have g := e.1.trans f.1.symm
        simp only [Prod.mk.injEq] at g
        obtain ⟨rfl, g⟩ := g
        have h1 := (mem_inc.1 hp).1
        have h2 := (mem_inc.1 hq).1
        have : p = q := hP (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2)
          (le_antisymm (e.2 q h2 g.symm) (f.2 p h1 g))
        subst q
        rfl
      · exact charge_unique hP hp hq e f
  rw [Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hc
  omega

/-!
## A large conic or irreducible cubic away from rich lines
-/

/-- In a non-pencil with few ordinary lines, a positive proportion of the points are on an
irreducible cubic or a conic without collinear triples. -/
private theorem large_curve (P : Finset Pt) (k : Pt → ℕ) (hF : Few P k) (hL : ¬ OnLine P)
    (hn : 10000000 ≤ P.card) :
    (∃ c : Fin 10 → ℝ, c ≠ 0 ∧ ¬ Reducible c ∧ P.card ≤ 1000000 * (onC P c).card) ∨
    (∃ A, ConicSet P A ∧ P.card ≤ 1000000 * A.card) := by
  classical
  obtain ⟨hP, ho, hcov, hsum⟩ := hF
  have hi := incidence_bound hP hL
  rw [card_inc hP] at hi
  let H := (verts P).filter fun v => 9 ≤ (ptsOn P v).card
  have hH : 2 * ∑ v ∈ H, (ptsOn P v).card ≤ 3 * (ordl P).card := by
    have : 9 * (verts P).card + 2 * ∑ v ∈ H, (ptsOn P v).card ≤
        3 * ∑ v ∈ verts P, (ptsOn P v).card + 3 * (ordl P).card := by
      unfold H
      rw [ordl, Finset.card_filter, Finset.sum_filter, Finset.card_eq_sum_ones,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have := two_le_card_ptsOn hP hv
      split_ifs <;> omega
    omega
  obtain ⟨p, hp, hkp⟩ := exists_small_k (Finset.card_pos.1 (by omega)) hsum
  obtain ⟨lab, h1, h2⟩ := hcov p hp
  let T := H.biUnion (ptsOn P)
  have hT : T.card ≤ ∑ v ∈ H, (ptsOn P v).card := Finset.card_biUnion_le
  let S := (P.erase p) \ T
  have hs : P.card < 4 * S.card + 4 := by
    have : (P.erase p).card ≤ S.card + T.card := Finset.card_le_card_sdiff_add_card
    have := Finset.card_erase_add_one hp
    omega
  have hSP : S ⊆ P := fun x hx => Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hx).1
  have hsmall : ∀ v, (ptsOn S v).card ≤ 8 := by
    intro v
    by_contra! hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (ptsOn S v).card by omega)
    obtain ⟨ha, ha'⟩ := mem_ptsOn.1 ha
    obtain ⟨hb, hb'⟩ := mem_ptsOn.1 hb
    have hv := (mem_verts hP).2 ⟨a, hSP ha, b, hSP hb, hab, ha', hb'⟩
    have hvH : v ∈ H := Finset.mem_filter.2 ⟨hv,
      hc.trans_le (Finset.card_le_card (ptsOn_mono hSP _))⟩
    exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_biUnion.2
      ⟨v, hvH, mem_ptsOn.2 ⟨hSP ha, ha'⟩⟩)
  have hx : ∀ x ∈ S, p ≠ x := fun x h => (Finset.mem_erase.1 (Finset.mem_sdiff.1 h).1).1.symm
  have hv : ∀ x ∈ S, ln p x ∈ verts P := fun x h => ln_mem_verts hP hp (hSP h) (hx x h)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := Finset.range (k p)) (f := fun x => lab (ln p x)) (n := P.card / 50000)
    (fun x h => Finset.mem_range.2 (h1 _ (hv x h) (ht_ln_left _ _)))
    (by rw [Finset.card_range]; nlinarith [Nat.div_mul_le_self P.card 50000,
      Nat.mul_le_mul_left (P.card / 50000) hkp])
  let F := S.filter fun x => lab (ln p x) = i
  change P.card / 50000 < F.card at hi
  have hFS : F ⊆ S := Finset.filter_subset _ _
  have hmem : ∀ x ∈ F, x ∈ ptsOn P (ln p x) := fun x h =>
    mem_ptsOn.2 ⟨hSP (hFS h), ht_ln_right (hP.ne hp (hSP (hFS h)) (hx x (hFS h)))⟩
  rcases h2 i with h | ⟨c, hc0, -, hc⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
    have hsub : F ⊆ ptsOn S (ln p x) := by
      intro y hy
      have e := h _ (hv y (hFS hy)) (ht_ln_left _ _) (Finset.mem_filter.1 hy).2 _
        (hv x (hFS hx)) (ht_ln_left _ _) (Finset.mem_filter.1 hx).2
      rw [← e]
      exact mem_ptsOn.2 ⟨hFS hy, (mem_ptsOn.1 (hmem y hy)).2⟩
    have := (Finset.card_le_card hsub).trans (hsmall _)
    omega
  have hFc : F ⊆ onC P c := fun x h => mem_onC.2 ⟨hSP (hFS h),
    (hc _ (hv x (hFS h)) (ht_ln_left _ _) (Finset.mem_filter.1 h).2).2 x (hmem x h)⟩
  by_cases hr : Reducible c
  swap
  · have := Finset.card_le_card hFc
    exact Or.inl ⟨c, hc0, hr, by omega⟩
  obtain ⟨q₁, q₂, hq₁, hq₂, hq⟩ := hr
  obtain ⟨q, hq0, hqF⟩ : ∃ q : Fin 6 → ℝ, q ≠ 0 ∧
      F.card ≤ 2 * (S.filter fun x => quad q x = 0).card := by
    let B := fun q : Fin 6 → ℝ => S.filter fun x => quad q x = 0
    have hu : F ⊆ B q₁ ∪ B q₂ := by
      intro x h
      rcases hq x (mem_onC.1 (hFc h)).2 with e | e
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hFS h, e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hFS h, e⟩)
    have := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    rcases le_total (B q₁).card (B q₂).card with h | h
    · exact ⟨q₂, hq₂, by change F.card ≤ 2 * (B q₂).card; omega⟩
    · exact ⟨q₁, hq₁, by change F.card ≤ 2 * (B q₁).card; omega⟩
  let A := P.filter fun x => quad q x = 0
  have hAP : A ⊆ P := Finset.filter_subset _ _
  have ha : (S.filter fun x => quad q x = 0) ⊆ A := Finset.filter_subset_filter _ hSP
  refine Or.inr ⟨A, ⟨hAP, ?_, q, hq0, fun x h => (Finset.mem_filter.1 h).2,
    fun x h e => Finset.mem_filter.2 ⟨h, e⟩⟩, by have := Finset.card_le_card ha; omega⟩
  intro v
  by_contra! hv
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hv
  have he : ∀ x ∈ ptsOn A v, x ∈ P ∧ quad q x = 0 ∧ lnf v x = 0 := by
    intro x h
    obtain ⟨h, e⟩ := mem_ptsOn.1 h
    exact ⟨hAP h, (Finset.mem_filter.1 h).2, lnf_eq_zero.2 e⟩
  obtain ⟨ha1, ha2, ha3⟩ := he a ha
  obtain ⟨hb1, hb2, hb3⟩ := he b hb
  obtain ⟨hc1, hc2, hc3⟩ := he c hc
  obtain ⟨g, hg, e⟩ := (show IsQuad (quad q) from ⟨q, fun _ => rfl⟩).of_line (hP.ne ha1 hb1 hab)
    (hP.ne ha1 hc1 hac) (hP.ne hb1 hc1 hbc) ha3 hb3 hc3 ha2 hb2 hc2
  have hg0 : ∃ x, g x ≠ 0 := by
    by_contra! hc
    exact hq0 (quad_eq_zero fun x => by rw [e x, hc x, mul_zero])
  obtain ⟨w, hw⟩ := card_lin_zero (hP.subset hSP) hg hg0
  have hu : (S.filter fun x => quad q x = 0) ⊆ ptsOn S v ∪ S.filter fun x => g x = 0 := by
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
    rw [e] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Finset.mem_union_left _ (mem_ptsOn.2 ⟨hx, lnf_eq_zero.1 h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have := hsmall w
  have := hsmall v
  omega

/-!
## Many ordinary lines through a second tangent point outside the set
-/

private theorem Tri.unique {P : Finset Pt} (hP : Gen P) {p x y r : Pt} (h1 : Tri P p x r)
    (h2 : Tri P p y r) : x = y := by
  have e1 := meet hP h1.1 h1.2.2.1 h1.2.2.2.2.1.symm (ht_ln_left p x) h1.2.2.2.2.2.2.1
    (ht_ln_left p y) h2.2.2.2.2.2.2.1
  have := h2.on_mid hP
  rw [← e1] at this
  rcases h1.mem h2.2.1 this with e | e | e
  · exact absurd e h2.2.2.2.1
  · exact e.symm
  · exact absurd e h2.2.2.2.2.2.1

private theorem Good3.tri {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} {p q : Pt} (hp : p ∈ P)
    (h : Good3 P c p q) : ∃ r, Tri P p q r ∧ cub c r = 0 := by
  obtain ⟨r, hr, hrp, hrq, h1, h2, h3⟩ := h.third hp (hP.ne hp h.1 h.2.1.symm)
  exact ⟨r, ⟨hp, h.1, hr, h.2.1, hrp, hrq.symm, h1, h3⟩, h2⟩

/-- The points of the cubic other than `x` that do not make a good pair with `x`. -/
private noncomputable def bad3 (P : Finset Pt) (c : Fin 10 → ℝ) (x : Pt) : Finset Pt := by
  classical exact (onC P c).filter fun q => q ≠ x ∧ ¬ Good3 P c x q

private theorem mem_bad3 {P : Finset Pt} {c : Fin 10 → ℝ} {x q : Pt} :
    q ∈ bad3 P c x ↔ q ∈ onC P c ∧ q ≠ x ∧ ¬ Good3 P c x q := by
  classical simp [bad3]

open Classical in
/-- The exceptional points `a` for the configuration based on `p`, `q`, `q'`. -/
private noncomputable def exc (P : Finset Pt) (c : Fin 10 → ℝ) (p q q' : Pt) : Finset Pt :=
  {p, q, q'} ∪ bad3 P c p ∪ bad3 P c q ∪
    ((onC P c).filter fun a => ∃ a', Tri P p a a' ∧ cub c a' = 0 ∧ ¬ Good3 P c q' a') ∪
    ((onC P c).filter fun a => gy c a = 0) ∪
    ((onC P c).filter fun a => gy c a ≠ 0 ∧ ht (xpt c q') (tline c a).1 = (tline c a).2)

open Classical in
private theorem card_exc_aux {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} {p q' : Pt} :
    ((onC P c).filter fun a => ∃ a', Tri P p a a' ∧ cub c a' = 0 ∧ ¬ Good3 P c q' a').card ≤
      (bad3 P c q').card + 1 := by
  classical
  have : ((onC P c).filter fun a => ∃ a', Tri P p a a' ∧ cub c a' = 0 ∧ ¬ Good3 P c q' a').card ≤
      (insert q' (bad3 P c q')).card := by
    refine card_le_of_rel (fun a a' => Tri P p a a') ?_ ?_
    · intro a ha
      obtain ⟨ha, a', h1, h3, h2⟩ := Finset.mem_filter.1 ha
      refine ⟨a', ?_, h1⟩
      by_cases e : a' = q'
      · rw [e]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_bad3.2 ⟨mem_onC.2 ⟨h1.2.2.1, h3⟩, e, h2⟩)
    · intro a _ b _ a' h1 h2
      exact Tri.unique hP h1 h2
  exact this.trans (Finset.card_insert_le _ _)

private theorem polar_of_tline {c : Fin 10 → ℝ} {a z : Pt} (ha : gy c a ≠ 0)
    (h : ht z (tline c a).1 = (tline c a).2) : gx c a * (z.1 - a.1) + gy c a * (z.2 - a.2) = 0 := by
  simp only [ht, tline, tslope] at h
  field_simp at h
  linear_combination h

open Classical in
private theorem card_exc {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c)
    (p q q' : Pt) :
    (exc P c p q q').card ≤ 3 + (bad3 P c p).card + (bad3 P c q).card + ((bad3 P c q').card + 1) +
      18 + 18 := by
  have hsub : ∀ {S : Finset Pt}, S ⊆ onC P c → Set.InjOn Prod.fst (S : Set Pt) := fun h =>
    hP.subset fun x hx => (mem_onC.1 (h hx)).1
  have h1 : ({p, q, q'} : Finset Pt).card ≤ 3 := Finset.card_le_three
  have h2 := card_exc_aux hP (c := c) (p := p) (q' := q')
  have h3 : ((onC P c).filter fun a => gy c a = 0).card ≤ 18 :=
    card_vert hc0 hc (hsub (Finset.filter_subset _ _)) fun a ha =>
      ⟨(mem_onC.1 (Finset.mem_filter.1 ha).1).2, (Finset.mem_filter.1 ha).2⟩
  have h4 : ((onC P c).filter fun a => gy c a ≠ 0 ∧
      ht (xpt c q') (tline c a).1 = (tline c a).2).card ≤ 18 :=
    card_polar hc0 hc (xpt c q') (hsub (Finset.filter_subset _ _)) fun a ha => by
      obtain ⟨ha, h1, h2⟩ := Finset.mem_filter.1 ha
      exact ⟨(mem_onC.1 ha).2, polar_of_tline h1 h2⟩
  unfold exc
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _).trans ?_
  omega

/-- Outside the exceptional points, the configuration exists, with `s ≠ s'`. -/
private theorem valid_cfg {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c)
    {p q q' a : Pt} (T1 : Tri P p q q') (fp : cub c p = 0) (fq : cub c q = 0)
    (hN' : Nice c q') (ha : a ∈ onC P c) (hae : a ∉ exc P c p q q') :
    ∃ a' s s', Cfg P p q q' a a' s s' ∧ s ≠ s' ∧ cub c a' = 0 ∧ cub c s = 0 ∧ cub c s' = 0 := by
  classical
  simp only [exc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    mem_bad3, not_or, not_and, not_not, not_exists] at hae
  obtain ⟨⟨⟨⟨⟨⟨hap, haq, haq'⟩, hb1⟩, hb2⟩, hb3⟩, hv⟩, hpol⟩ := hae
  have fa := (mem_onC.1 ha).2
  obtain ⟨a', T2, fa'⟩ := (hb1 ha hap).tri hP T1.1
  obtain ⟨s, T3, fs⟩ := (hb2 ha haq).tri hP T1.2.1
  obtain ⟨s', T4, fs'⟩ := (hb3 ha a' T2 fa').tri hP T1.2.2.1
  have hcfg : Cfg P p q q' a a' s s' := ⟨T1, T2, T3, T4, haq, haq', (hb3 ha a' T2 fa').2.1⟩
  refine ⟨a', s, s', hcfg, fun hss => ?_, fa', fs, fs'⟩
  have hgy : gy c a ≠ 0 := hv ha
  exact hpol ha hgy (xpt_on_tangent hP hc0 hc hN' hgy hcfg hss fp fq fa fa' fs)

/-- The points of `P` off the cubic. -/
private noncomputable def offC (P : Finset Pt) (c : Fin 10 → ℝ) : Finset Pt := by
  classical exact P.filter fun x => cub c x ≠ 0

private theorem mem_offC {P : Finset Pt} {c : Fin 10 → ℝ} {x : Pt} :
    x ∈ offC P c ↔ x ∈ P ∧ cub c x ≠ 0 := by
  classical simp [offC]

private theorem eq_of_line {v x y : Pt} (hx : ht x v.1 = v.2) (hy : ht y v.1 = v.2)
    (h : x.1 = y.1) :
    x = y := by
  refine Prod.ext h ?_
  unfold ht at hx hy
  rw [h] at hx; linarith

open Classical in
/-- If the second point `X` of the tangent at a nice point `p` is not in `P`, many ordinary lines
pass through `X`. -/
private theorem card_lines_through {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {p q q' : Pt} (hN : Nice c p) (hX : xpt c p ∉ P) (T1 : Tri P p q q')
    (fq : cub c q = 0) (fq' : cub c q' = 0) (hN' : Nice c q') :
    (onC P c).card ≤ 2 * ((ordl P).filter fun v => ht (xpt c p) v.1 = v.2).card +
      (exc P c p q q').card + 2 * (offC P c).card := by
  set X := xpt c p
  set E := offC P c
  set L := (ordl P).filter fun v => ht X v.1 = v.2
  have fX : cub c X = 0 := hN.xpt_on
  have fp := hN.1
  set Ok := (onC P c).filter fun a => ∃ a' s s', Cfg P p q q' a a' s s' ∧ s ≠ s' ∧
    cub c a' = 0 ∧ cub c s = 0 ∧ cub c s' = 0 ∧ ∀ e ∈ E, ¬ ht e (ln s s').1 = (ln s s').2
  set Sp : Pt → Finset Pt := fun e => (onC P c).filter fun a => ∃ a' s s',
    Cfg P p q q' a a' s s' ∧ s ≠ s' ∧ cub c a' = 0 ∧ cub c s = 0 ∧ cub c s' = 0 ∧
      ht e (ln s s').1 = (ln s s').2
  have hcover : onC P c ⊆ exc P c p q q' ∪ Ok ∪ E.biUnion Sp := by
    intro a ha
    by_cases hae : a ∈ exc P c p q q'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hae)
    obtain ⟨a', s, s', hcfg, hss, fa', fs, fs'⟩ := valid_cfg hP hc0 hc T1 fp fq hN' ha hae
    by_cases hE : ∃ e ∈ E, ht e (ln s s').1 = (ln s s').2
    · obtain ⟨e, he, hel⟩ := hE
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2
        ⟨ha, a', s, s', hcfg, hss, fa', fs, fs', hel⟩⟩)
    · push Not at hE
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨ha, a', s, s', hcfg, hss, fa', fs, fs', hE⟩))
  have hOk : Ok.card ≤ 2 * L.card := by
    have h1 : Ok.card ≤ (L.sigma fun v => ptsOn P v).card := by
      refine card_le_of_rel (fun a i => ∃ a' s', Tri P p a a' ∧ Tri P q a i.2 ∧
        Tri P q' a' s' ∧ i.1 = ln i.2 s') ?_ ?_
      · intro a ha
        obtain ⟨ha, a', s, s', hcfg, hss, fa', fs, fs', hE⟩ := Finset.mem_filter.1 ha
        have hon := xpt_on_line hP hN hcfg hss fq fq' (mem_onC.1 ha).2 fa' fs fs'
        have hsP := hcfg.T3.2.2.1
        have hs'P := hcfg.T4.2.2.1
        have hxs := hP.ne hsP hs'P hss
        have hpts : ptsOn P (ln s s') = {s, s'} := by
          ext z
          simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hzl⟩
            by_contra hne
            push Not at hne
            have fz : cub c z = 0 := by
              by_contra hfz
              exact hE z (mem_offC.2 ⟨hz, hfz⟩) hzl
            have hXs : X ≠ s := fun e => hX (e ▸ hsP)
            have hXs' : X ≠ s' := fun e => hX (e ▸ hs'P)
            have hXz : X ≠ z := fun e => hX (e ▸ hz)
            have hS : ({z, s, s', X} : Finset Pt).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2, hXz.symm]),
                Finset.card_insert_of_notMem (by simp [hss, hXs.symm]),
                Finset.card_insert_of_notMem (by simp [hXs'.symm]), Finset.card_singleton]
            have hl : ∀ x ∈ ({z, s, s', X} : Finset Pt), ht x (ln s s').1 = (ln s s').2 := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              exacts [hzl, ht_ln_left _ _, ht_ln_right hxs, hon]
            have := card_line_cubic' hc0 hc (injOn_line hl) (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              exacts [fz, fs, fs', fX]) hl
            omega
          · rintro (rfl | rfl)
            exacts [⟨hsP, ht_ln_left _ _⟩, ⟨hs'P, ht_ln_right hxs⟩]
        refine ⟨⟨ln s s', s⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_ordl.2
          ⟨ln_mem_verts hP hsP hs'P hss, by rw [hpts]; exact Finset.card_pair hss⟩, hon⟩,
          mem_ptsOn.2 ⟨hsP, ht_ln_left _ _⟩⟩, a', s', hcfg.T2, hcfg.T3, hcfg.T4, rfl⟩
      · rintro a - b - ⟨v, x⟩ ⟨a', s', -, h1, -⟩ ⟨b', t', -, h2, -⟩
        exact Tri.unique hP h1 h2
    have h2 : (L.sigma fun v => ptsOn P v).card = 2 * L.card := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun v hv =>
        (mem_ordl.1 (Finset.mem_filter.1 hv).1).2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hSp : ∀ e ∈ E, (Sp e).card ≤ 2 := by
    intro e he
    obtain ⟨heP, hfe⟩ := mem_offC.1 he
    have hXe : X ≠ e := fun h => hX (h ▸ heP)
    by_cases hx1 : X.1 = e.1
    · have : Sp e = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        obtain ⟨ha', a', s, s', hcfg, hss, fa', fs, fs', hel⟩ := Finset.mem_filter.1 ha
        have hon := xpt_on_line hP hN hcfg hss fq fq' (mem_onC.1 ha').2 fa' fs fs'
        exact hXe (eq_of_line hon hel hx1)
      rw [this]; simp
    set T := (onC P c).filter fun x => ht x (ln X e).1 = (ln X e).2
    have hT : T.card ≤ 2 := by
      have hXT : X ∉ T := fun h => hX (mem_onC.1 (Finset.mem_filter.1 h).1).1
      have hl : ∀ x ∈ insert X T, ht x (ln X e).1 = (ln X e).2 := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ht_ln_left _ _
        · exact (Finset.mem_filter.1 hx).2
      have := card_line_cubic' hc0 hc (injOn_line hl) (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact fX
        · exact (mem_onC.1 (Finset.mem_filter.1 hx).1).2) hl
      rw [Finset.card_insert_of_notMem hXT] at this
      omega
    refine le_trans ?_ hT
    refine card_le_of_rel (fun a x => Tri P q a x) ?_ ?_
    · intro a ha
      obtain ⟨ha, a', s, s', hcfg, hss, fa', fs, fs', hel⟩ := Finset.mem_filter.1 ha
      have hon := xpt_on_line hP hN hcfg hss fq fq' (mem_onC.1 ha).2 fa' fs fs'
      have e1 : ln s s' = ln X e := eq_ln hx1 hon hel
      refine ⟨s, Finset.mem_filter.2 ⟨mem_onC.2 ⟨hcfg.T3.2.2.1, fs⟩, ?_⟩, hcfg.T3⟩
      rw [← e1]; exact ht_ln_left _ _
    · intro a _ b _ x h1 h2
      exact Tri.unique hP h1 h2
  have h3 : (E.biUnion Sp).card ≤ 2 * E.card := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hSp
  have h4 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-!
## Counting facts for the cubic case
-/

open Classical in
/-- Points off an irreducible cubic carrying many points have large class numbers. -/
private theorem card_offC_mul {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {k : Pt → ℕ} (hk : ∀ p ∈ P, Covered P p (k p)) :
    (offC P c).card * (onC P c).card ≤ 18 * ∑ p ∈ P, k p := by
  have h1 : ∀ x ∈ offC P c, (onC P c).card ≤ 18 * k x := by
    intro x hx
    obtain ⟨hxP, hxc⟩ := mem_offC.1 hx
    by_contra hlt
    push Not at hlt
    exact hxc (class_cubic hP hc0 hc hxP (hk x hxP) (fun y hy => (mem_onC.1 hy).1)
      (fun h => hxc (mem_onC.1 h).2) (fun y hy => (mem_onC.1 hy).2) hlt).1
  calc (offC P c).card * (onC P c).card = ∑ x ∈ offC P c, (onC P c).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ offC P c, 18 * k x := Finset.sum_le_sum h1
    _ = 18 * ∑ x ∈ offC P c, k x := by rw [Finset.mul_sum]
    _ ≤ 18 * ∑ p ∈ P, k p := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
        fun x hx => (mem_offC.1 hx).1)

private theorem tangent_of_gy {c : Fin 10 → ℝ} {p : Pt} (h : gy c p ≠ 0) :
    gx c p + tslope c p * gy c p = 0 := by
  unfold tslope; field_simp; ring

private theorem s3_coeffs {c : Fin 10 → ℝ} (hc0 : c ≠ 0) (hc : ¬ Reducible c) :
    ¬ (c 6 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ c 9 = 0) := by
  rintro ⟨h6, h7, h8, h9⟩
  set q : Fin 6 → ℝ := ![c 0, c 1, c 2, c 3, c 4, c 5]
  have hq : ∀ p, cub c p = quad q p := fun p => by
    simp [cub, quad, q, h6, h7, h8, h9]
  have hq0 : q ≠ 0 := by
    intro h
    refine hc0 (cub_eq_zero fun p => by rw [hq, h]; simp [quad])
  exact hc ⟨q, q, hq0, hq0, fun p hp => Or.inl (by rw [← hq]; exact hp)⟩

open Classical in
/-- At most 90 points of an irreducible cubic are not nice. -/
private theorem card_not_nice {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) : ((onC P c).filter fun p => ¬ Nice c p).card ≤ 90 := by
  have hsub : ∀ {S : Finset Pt}, S ⊆ onC P c → Set.InjOn Prod.fst (S : Set Pt) := fun h =>
    hP.subset fun x hx => (mem_onC.1 (h hx)).1
  set S1 := (onC P c).filter fun p => gy c p = 0
  set S2 := (onC P c).filter fun p => gy c p ≠ 0 ∧ s2 c p (tslope c p) = 0
  set S3 := (onC P c).filter fun p => gy c p ≠ 0 ∧ s3 c (tslope c p) = 0
  have hcov : ((onC P c).filter fun p => ¬ Nice c p) ⊆ S1 ∪ S2 ∪ S3 := by
    intro p hp
    obtain ⟨hp, hn⟩ := Finset.mem_filter.1 hp
    have h0 := (mem_onC.1 hp).2
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S3]
    by_cases h1 : gy c p = 0
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    by_cases h2 : s2 c p (tslope c p) = 0
    · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
    by_cases h3 : s3 c (tslope c p) = 0
    · exact Or.inr ⟨hp, h1, h3⟩
    exact absurd ⟨h0, h1, h2, h3⟩ hn
  have c1 : S1.card ≤ 18 := card_vert hc0 hc (hsub (Finset.filter_subset _ _)) fun p hp =>
    ⟨(mem_onC.1 (Finset.mem_filter.1 hp).1).2, (Finset.mem_filter.1 hp).2⟩
  have c2 : S2.card ≤ 18 := card_flex hc0 hc (hsub (Finset.filter_subset _ _)) fun p hp => by
    obtain ⟨hp, h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨(mem_onC.1 hp).2, h1, tslope c p, tangent_of_gy h1, h2⟩
  have c3 : S3.card ≤ 54 := by
    have hroots : (S3.image (tslope c)).card ≤ 3 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq
        (show 4 ≤ (S3.image (tslope c)).card by omega)
      have eT := T.equivFinOfCardEq hT4
      set m : Fin 4 → ℝ := fun i => (eT.symm i : ℝ)
      have hm : ∀ i, s3 c (m i) = 0 := fun i => by
        obtain ⟨p, hp, hpm⟩ := Finset.mem_image.1 (hT (eT.symm i).2)
        rw [show m i = _ from hpm.symm]
        exact (Finset.mem_filter.1 hp).2.2
      have hne : ∀ i j, i ≠ j → m i ≠ m j := fun i j h e =>
        h (eT.symm.injective (Subtype.ext e))
      have e : ∀ i, c 6 + c 7 * m i + c 8 * m i ^ 2 + c 9 * m i ^ 3 = 0 := hm
      obtain ⟨h6, h7, h8, h9⟩ := poly3_zero (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 1 2 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
        (e 0) (e 1) (e 2) (e 3)
      exact s3_coeffs hc0 hc ⟨h6, h7, h8, h9⟩
    have := Finset.card_le_mul_card_image_of_maps_to (s := S3) (f := tslope c)
      (fun p hp => Finset.mem_image_of_mem _ hp) 18 fun m _ => by
        refine card_polar_inf hc0 hc m (hsub fun x hx => (Finset.mem_filter.1
          (Finset.mem_filter.1 hx).1).1) fun p hp => ?_
        obtain ⟨hp, hpm⟩ := Finset.mem_filter.1 hp
        obtain ⟨hp, h1, -⟩ := Finset.mem_filter.1 hp
        refine ⟨(mem_onC.1 hp).2, ?_⟩
        rw [← hpm]; exact tangent_of_gy h1
    omega
  have := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private theorem grad_line (c : Fin 10 → ℝ) (p : Pt) (m s : ℝ) :
    gx c (p.1 + s, p.2 + s * m) + m * gy c (p.1 + s, p.2 + s * m) =
      gx c p + m * gy c p + 2 * s * s2 c p m + 3 * s ^ 2 * s3 c m := by
  simp only [gx, gy, s2, s3]; ring

private theorem Nice.xpt_ne {c : Fin 10 → ℝ} {p : Pt} (h : Nice c p) : xpt c p ≠ p := fun e => by
  have := congrArg Prod.fst e
  simp only [xpt, add_eq_left] at this
  exact h.tpar_ne this

private theorem on_tline (c : Fin 10 → ℝ) (p : Pt) : ht p (tline c p).1 = (tline c p).2 := by
  simp only [ht, tline]; ring

private theorem xpt_on_tline (c : Fin 10 → ℝ) (p : Pt) : ht (xpt c p) (tline c p).1 =
    (tline c p).2 := by
  simp only [ht, tline, xpt]; ring

/-- A point of the cubic on the tangent at a nice point `p` is `p` or its second point. -/
private theorem Nice.on_tline {c : Fin 10 → ℝ} {p z : Pt} (h : Nice c p) (hz : cub c z = 0)
    (hzl : ht z (tline c p).1 = (tline c p).2) : z = p ∨ z = xpt c p := by
  have hz' : z = (p.1 + (z.1 - p.1), p.2 + (z.1 - p.1) * tslope c p) := by
    simp only [ht, tline] at hzl
    ext
    · simp
    · simp only; linarith
  have := h.on_tangent (z.1 - p.1)
  rw [← hz', hz] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · left; rw [hz']; ext <;> simp [pow_eq_zero_iff two_ne_zero |>.1 h2]
    · exact absurd h2 h.2.2.2
  · right
    rw [hz', xpt, sub_eq_zero.1 h1]

/-- Two distinct nice points have distinct tangents. -/
private theorem tline_inj {c : Fin 10 → ℝ} {p p' : Pt} (h : Nice c p) (h' : Nice c p')
    (hfp' : cub c p' = 0) (e : tline c p = tline c p') : p = p' := by
  by_contra hne
  have hp' : ht p' (tline c p).1 = (tline c p).2 := by rw [e]; exact on_tline c p'
  rcases h.on_tline hfp' hp' with e1 | e1
  · exact hne e1.symm
  have hm : tslope c p' = tslope c p := (congrArg Prod.fst e).symm
  have t1 := h'.tangent
  rw [hm, e1, xpt, grad_line, h.tangent] at t1
  have hs3 := h.2.2.2
  have hs2 := h.2.2.1
  have hσ : tpar c p * s3 c (tslope c p) = -s2 c p (tslope c p) := by
    rw [tpar]; field_simp
  have : tpar c p * s2 c p (tslope c p) = 0 := by
    linear_combination -t1 + 3 * tpar c p * hσ
  rcases mul_eq_zero.1 this with h1 | h1
  · exact h.tpar_ne h1
  · exact hs2 h1

/-!
## The case of an irreducible cubic
-/

open Classical in
/-- A good partner `q` of `p` whose third point is nice, both with small class numbers. -/
private theorem exists_partner {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {k : Pt → ℕ} (K : ℕ) {p : Pt} (hp : p ∈ P)
    (hbig : 1 + (bad3 P c p).card + 2 * ((onC P c).filter fun x => K < k x).card + 90 <
      (onC P c).card) :
    ∃ q q', Tri P p q q' ∧ cub c q = 0 ∧ cub c q' = 0 ∧ k q ≤ K ∧ k q' ≤ K ∧ Nice c q' := by
  set H := (onC P c).filter fun x => K < k x
  set Q := (onC P c).filter fun q => ∃ q', Tri P p q q' ∧ cub c q' = 0 ∧ (K < k q' ∨ ¬ Nice c q')
  have hQ : Q.card ≤ H.card + 90 := by
    have h1 : Q.card ≤ (H ∪ (onC P c).filter fun x => ¬ Nice c x).card := by
      refine card_le_of_rel (fun q q' => Tri P p q q') ?_ ?_
      · intro q hq
        obtain ⟨-, q', h1, h2, h3⟩ := Finset.mem_filter.1 hq
        refine ⟨q', ?_, h1⟩
        have hq' : q' ∈ onC P c := mem_onC.2 ⟨h1.2.2.1, h2⟩
        rcases h3 with h3 | h3
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq', h3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq', h3⟩)
      · intro a _ b _ x h1 h2
        exact Tri.unique hP h1 h2
    have := card_not_nice hP hc0 hc (P := P)
    have := Finset.card_union_le H ((onC P c).filter fun x => ¬ Nice c x)
    omega
  have hsub : ({p} ∪ bad3 P c p ∪ H ∪ Q).card < (onC P c).card := by
    have := Finset.card_union_le ({p} ∪ bad3 P c p ∪ H) Q
    have := Finset.card_union_le ({p} ∪ bad3 P c p) H
    have := Finset.card_union_le ({p} : Finset Pt) (bad3 P c p)
    simp only [Finset.card_singleton] at *
    omega
  obtain ⟨q, hq, hqn⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_union, Finset.mem_singleton, mem_bad3, Finset.mem_filter, not_or,
    not_and, not_exists, H, Q] at hqn
  obtain ⟨⟨⟨hqp, hqb⟩, hqH⟩, hqQ⟩ := hqn
  have hg : Good3 P c p q := by
    by_contra h
    exact hqb hq hqp h
  obtain ⟨q', T1, fq'⟩ := hg.tri hP hp
  have h3 := hqQ hq q' T1 fq'
  push Not at h3
  exact ⟨q, q', T1, (mem_onC.1 hq).2, fq', not_lt.1 (hqH hq), h3.1, h3.2⟩

private theorem card_bad3' {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} (hc0 : c ≠ 0)
    (hc : ¬ Reducible c) {p : Pt} (hp : p ∈ P) {k : ℕ} (hk : Covered P p k) :
    (bad3 P c p).card ≤ 18 * k := by
  unfold bad3; exact card_bad3 hP hc0 hc hp hk

open Classical in
private theorem tline_mem_ordl {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ} {p : Pt} (hp : p ∈ P)
    (hN : Nice c p) (hX : xpt c p ∈ P) (hE : ∀ e ∈ offC P c, ¬ ht e (tline c p).1 = (tline c p).2) :
    tline c p ∈ ordl P := by
  have hne := hN.xpt_ne
  have hpts : ptsOn P (tline c p) = {p, xpt c p} := by
    ext z
    simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hzl⟩
      by_cases fz : cub c z = 0
      · exact hN.on_tline fz hzl
      · exact absurd hzl (hE z (mem_offC.2 ⟨hz, fz⟩))
    · rintro (rfl | rfl)
      exacts [⟨hp, on_tline c _⟩, ⟨hX, xpt_on_tline c p⟩]
  refine mem_ordl.2 ⟨(mem_verts hP).2 ⟨p, hp, xpt c p, hX, hne.symm, on_tline c p,
    xpt_on_tline c p⟩, by rw [hpts]; exact Finset.card_pair hne.symm⟩

open Classical in
private theorem cubic_bound' (M : ℕ) (P : Finset Pt) (k : Pt → ℕ) (hF : Few P k) (c : Fin 10 → ℝ)
    (hc0 : c ≠ 0) (hc : ¬ Reducible c) (hM : P.card ≤ M * (onC P c).card) :
    P.card < 6000000 * M + 6000000 := by
  obtain ⟨hP, h2, hcov, hsum⟩ := hF
  have hGE : (onC P c).card + (offC P c).card = P.card := by
    have := Finset.card_filter_add_card_filter_not (s := P) (fun x => cub c x = 0)
    simpa [onC, offC] using this
  by_contra hn
  push Not at hn
  have hG0 : 0 < (onC P c).card := by
    rcases Nat.eq_zero_or_pos (onC P c).card with h | h
    · rw [h, mul_zero] at hM; omega
    · exact h
  have hE : (offC P c).card ≤ 109530 * M := by
    have h1 := card_offC_mul hP hc0 hc hcov
    have h3 : (offC P c).card * (onC P c).card ≤ 109530 * M * (onC P c).card := by
      calc (offC P c).card * (onC P c).card ≤ 18 * ∑ p ∈ P, k p := h1
        _ ≤ 18 * (6085 * P.card) := Nat.mul_le_mul_left _ hsum
        _ ≤ 18 * (6085 * (M * (onC P c).card)) := by gcongr
        _ = 109530 * M * (onC P c).card := by ring
    exact Nat.le_of_mul_le_mul_right h3 hG0
  set K := 48680
  set H := (onC P c).filter fun x => K < k x
  have hH : 8 * H.card ≤ P.card := by
    have h1 : H.card * (K + 1) ≤ ∑ p ∈ P, k p := by
      calc H.card * (K + 1) = ∑ x ∈ H, (K + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ H, k x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
        _ ≤ ∑ p ∈ P, k p := Finset.sum_le_sum_of_subset fun x hx =>
            (mem_onC.1 (Finset.mem_filter.1 hx).1).1
    omega
  set N0 := (onC P c).filter fun p => Nice c p ∧ k p ≤ K
  have hN0 : (onC P c).card ≤ N0.card + H.card + 90 := by
    have hsub : (onC P c) ⊆ N0 ∪ H ∪ (onC P c).filter fun p => ¬ Nice c p := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, N0, H]
      by_cases h1 : Nice c p
      · by_cases h3 : k p ≤ K
        · exact Or.inl (Or.inl ⟨hp, h1, h3⟩)
        · exact Or.inl (Or.inr ⟨hp, not_le.1 h3⟩)
      · exact Or.inr ⟨hp, h1⟩
    have hnn : ((onC P c).filter fun p => ¬ Nice c p).card ≤ 90 := card_not_nice hP hc0 hc
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hN0mem : ∀ p ∈ N0, p ∈ P ∧ Nice c p ∧ k p ≤ K := fun p hp => by
    obtain ⟨h1, h3, h4⟩ := Finset.mem_filter.1 hp
    exact ⟨(mem_onC.1 h1).1, h3, h4⟩
  by_cases hA : ∃ p1 ∈ N0, ∃ p2 ∈ N0, xpt c p1 ∉ P ∧ xpt c p2 ∉ P ∧ xpt c p1 ≠ xpt c p2
  · obtain ⟨p1, hp1, p2, hp2, hX1, hX2, hX12⟩ := hA
    have lines : ∀ p ∈ N0, xpt c p ∉ P → (onC P c).card ≤
        2 * ((ordl P).filter fun v => ht (xpt c p) v.1 = v.2).card +
          (40 + 54 * K) + 2 * (offC P c).card := by
      intro p hp hX
      obtain ⟨hpP, hN, hkp⟩ := hN0mem p hp
      have hb := card_bad3' hP hc0 hc hpP (hcov p hpP)
      have hHH : ((onC P c).filter fun x => K < k x).card = H.card := rfl
      obtain ⟨q, q', T1, fq, fq', hkq, hkq', hN'⟩ := exists_partner hP hc0 hc K hpP
        (by rw [hHH]; omega)
      have h1 := card_lines_through hP hc0 hc hN hX T1 fq fq' hN'
      have h3 := card_exc hP hc0 hc p q q'
      have h4 := card_bad3' hP hc0 hc T1.2.1 (hcov q T1.2.1)
      have h5 := card_bad3' hP hc0 hc T1.2.2.1 (hcov q' T1.2.2.1)
      have : 18 * k p + 18 * k q + 18 * k q' ≤ 54 * K := by omega
      omega
    have l1 := lines p1 hp1 hX1
    have l2 := lines p2 hp2 hX2
    set L1 := (ordl P).filter fun v => ht (xpt c p1) v.1 = v.2
    set L2 := (ordl P).filter fun v => ht (xpt c p2) v.1 = v.2
    have hU : (L1 ∪ L2).card ≤ (ordl P).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hI : (L1 ∩ L2).card ≤ 1 := by
      refine Finset.card_le_one.2 fun v hv w hw => ?_
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.1 hv
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
      have a1 := (Finset.mem_filter.1 hv1).2
      have a2 := (Finset.mem_filter.1 hv2).2
      have b1 := (Finset.mem_filter.1 hw1).2
      have b2 := (Finset.mem_filter.1 hw2).2
      by_cases hx : (xpt c p1).1 = (xpt c p2).1
      · exact absurd (eq_of_line a1 a2 hx) hX12
      · exact (eq_ln hx a1 a2).trans (eq_ln hx b1 b2).symm
    have := Finset.card_union_add_card_inter L1 L2
    omega
  · push Not at hA
    set B := N0.filter fun p => xpt c p ∉ P
    have hB : B.card ≤ 18 := by
      rcases B.eq_empty_or_nonempty with h | ⟨p0, hp0⟩
      · rw [h]; simp
      have hall : ∀ p ∈ B, xpt c p = xpt c p0 := fun p hp =>
        hA p (Finset.mem_filter.1 hp).1 p0 (Finset.mem_filter.1 hp0).1
          (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hp0).2
      refine card_polar hc0 hc (xpt c p0) (hP.subset fun x hx =>
        (hN0mem x (Finset.mem_filter.1 hx).1).1) fun p hp => ?_
      obtain ⟨hpN, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, hN, -⟩ := hN0mem p hpN
      refine ⟨hN.1, ?_⟩
      rw [← hall p hp]
      exact polar_of_tline hN.2.1 (xpt_on_tline c p)
    set Sp : Pt → Finset Pt := fun e => N0.filter fun p => ht e (tline c p).1 = (tline c p).2
    have hSp : ∀ e ∈ (offC P c), (Sp e).card ≤ 18 := fun e _ =>
      card_polar hc0 hc e (hP.subset fun x hx => (hN0mem x (Finset.mem_filter.1 hx).1).1)
        fun p hp => by
          obtain ⟨hpN, hel⟩ := Finset.mem_filter.1 hp
          obtain ⟨-, hN, -⟩ := hN0mem p hpN
          exact ⟨hN.1, polar_of_tline hN.2.1 hel⟩
    set N1 := N0.filter fun p => xpt c p ∈ P ∧
      ∀ e ∈ (offC P c), ¬ ht e (tline c p).1 = (tline c p).2
    have hcov1 : N0 ⊆ N1 ∪ B ∪ (offC P c).biUnion Sp := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, N1, B, Sp]
      by_cases h1 : xpt c p ∈ P
      · by_cases h3 : ∀ e ∈ (offC P c), ¬ ht e (tline c p).1 = (tline c p).2
        · exact Or.inl (Or.inl ⟨hp, h1, h3⟩)
        · push Not at h3
          obtain ⟨e, he, hel⟩ := h3
          exact Or.inr ⟨e, he, hp, hel⟩
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
    have hbU : ((offC P c).biUnion Sp).card ≤ 18 * (offC P c).card := by
      refine (Finset.card_biUnion_le).trans ?_
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hSp
    have hN1 : N1.card ≤ (ordl P).card := by
      refine card_le_of_rel (fun p v => v = tline c p) ?_ ?_
      · intro p hp
        obtain ⟨hpN, hX, hE'⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpP, hN, -⟩ := hN0mem p hpN
        exact ⟨tline c p, tline_mem_ordl hP hpP hN hX hE', rfl⟩
      · intro p hp p' hp' v h1 h3
        obtain ⟨hpN, -⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpN', -⟩ := Finset.mem_filter.1 hp'
        exact tline_inj (hN0mem p hpN).2.1 (hN0mem p' hpN').2.1 (hN0mem p' hpN').2.1.1
          (h1.symm.trans h3)
    have := (Finset.card_le_card hcov1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega

/-!
## A large subset without collinear triples
-/

open Classical in
/-- If a subset `A` with no three collinear points has at least three more points than the rest
of `P`, then `P` has at least half as many ordinary lines as points. -/
private theorem many_chords {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA : ∀ v, (ptsOn A v).card ≤ 2) (h3 : (P \ A).card + 3 ≤ A.card) :
    P.card ≤ 2 * (ordl P).card := by
  set B := P \ A
  have hcard : A.card + B.card = P.card := by
    rw [Finset.card_sdiff_of_subset hAP]; have := Finset.card_le_card hAP; omega
  set G := A.offDiag.filter fun x => ptsOn P (ln x.1 x.2) = {x.1, x.2}
  have hG : G.card ≤ 2 * (ordl P).card := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := G) (t := ordl P)
      (f := fun x => ln x.1 x.2) (fun x hx => by
        obtain ⟨hx, hpts⟩ := Finset.mem_filter.1 hx
        obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hx
        exact mem_ordl.2 ⟨ln_mem_verts hP (hAP h1) (hAP h2) h3, by
          rw [hpts]; exact Finset.card_pair h3⟩) 2 (fun v hv => by
        refine (Finset.card_le_card (t := (ptsOn P v).offDiag) fun x hx => ?_).trans ?_
        · obtain ⟨hxG, hxv⟩ := Finset.mem_filter.1 hx
          obtain ⟨hx', hpts⟩ := Finset.mem_filter.1 hxG
          have hne := (Finset.mem_offDiag.1 hx').2.2
          rw [← hxv, hpts]; simp [hne]
        · rw [Finset.offDiag_card, (mem_ordl.1 hv).2])
    omega
  have hbad : ∀ a ∈ A, A.card ≤ ((A.erase a).filter fun b => ptsOn P (ln a b) = {a, b}).card +
      B.card + 1 := by
    intro a ha
    have h1 : ((A.erase a).filter fun b => ¬ ptsOn P (ln a b) = {a, b}).card ≤ B.card := by
      refine card_le_of_rel (fun b x => x ∈ B ∧ ht x (ln a b).1 = (ln a b).2) ?_ ?_
      · intro b hb
        obtain ⟨hb, hpts⟩ := Finset.mem_filter.1 hb
        obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
        have hx := hP.ne (hAP ha) (hAP hb) (Ne.symm hba)
        by_contra hcon
        push Not at hcon
        refine hpts ?_
        ext z
        simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hzl⟩
          by_cases hzA : z ∈ A
          · by_contra hne
            push Not at hne
            have : ({a, b, z} : Finset Pt) ⊆ ptsOn A (ln a b) := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              exacts [mem_ptsOn.2 ⟨ha, ht_ln_left _ _⟩, mem_ptsOn.2 ⟨hb, ht_ln_right hx⟩,
                mem_ptsOn.2 ⟨hzA, hzl⟩]
            have h4 := Finset.card_le_card this
            rw [Finset.card_eq_three.2 ⟨a, b, z, Ne.symm hba, hne.1.symm, hne.2.symm, rfl⟩] at h4
            have := hA (ln a b)
            omega
          · have hmem : z ∈ B := Finset.mem_sdiff.2 ⟨hz, hzA⟩
            exact absurd hzl (hcon z hmem hmem)
        · rintro (rfl | rfl)
          exacts [⟨hAP ha, ht_ln_left _ _⟩, ⟨hAP hb, ht_ln_right hx⟩]
      · rintro b hb b' hb' x ⟨hxB, h1⟩ ⟨-, h2⟩
        obtain ⟨hb, -⟩ := Finset.mem_filter.1 hb
        obtain ⟨hb', -⟩ := Finset.mem_filter.1 hb'
        obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
        obtain ⟨hba', hb'⟩ := Finset.mem_erase.1 hb'
        have hxA := (Finset.mem_sdiff.1 hxB).2
        have hxa : a ≠ x := fun e => hxA (e ▸ ha)
        have hpx := hP.ne (hAP ha) (Finset.mem_sdiff.1 hxB).1 hxa
        have e1 := (eq_ln hpx (ht_ln_left a b) h1).trans (eq_ln hpx (ht_ln_left a b') h2).symm
        by_contra hbb
        have : ({a, b, b'} : Finset Pt) ⊆ ptsOn A (ln a b) := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact mem_ptsOn.2 ⟨ha, ht_ln_left _ _⟩
          · exact mem_ptsOn.2 ⟨hb, ht_ln_right (hP.ne (hAP ha) (hAP hb) (Ne.symm hba))⟩
          · exact mem_ptsOn.2 ⟨hb', by rw [e1]; exact ht_ln_right (hP.ne (hAP ha) (hAP hb')
              (Ne.symm hba'))⟩
        have h4 := Finset.card_le_card this
        rw [Finset.card_eq_three.2 ⟨a, b, b', Ne.symm hba, Ne.symm hba', hbb, rfl⟩] at h4
        have := hA (ln a b)
        omega
    have h2 := Finset.card_filter_add_card_filter_not (s := A.erase a)
      (fun b => ptsOn P (ln a b) = {a, b})
    have h3 := Finset.card_erase_of_mem ha
    omega
  have hGsum : A.card * (A.card - B.card - 1) ≤ G.card := by
    have : G.card = ∑ a ∈ A, ((A.erase a).filter fun b => ptsOn P (ln a b) = {a, b}).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hpts⟩ := Finset.mem_filter.1 hx
        obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hx
        exact Finset.mem_sigma.2 ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Ne.symm h3, h2⟩,
          hpts⟩⟩
      · intro x _ y _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 hab
        obtain ⟨hb, hpts⟩ := Finset.mem_filter.1 hb
        obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
        exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨ha, hb, Ne.symm hba⟩, hpts⟩,
          rfl⟩
    rw [this]
    calc A.card * (A.card - B.card - 1) = ∑ a ∈ A, (A.card - B.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => by have := hbad a ha; omega
  have : A.card + B.card ≤ A.card * (A.card - B.card - 1) := by
    have h4 : 2 ≤ A.card - B.card - 1 := by omega
    nlinarith
  omega

/-!
## A line holding at least half of the points
-/

open Classical in
/-- If a line holds at least half of the points of a set not contained in it, the set has at least
half as many ordinary lines as points. -/
private theorem near_pencil {P : Finset Pt} (hP : Gen P) (v : Pt) (hQ : ∃ x ∈ P, ¬ ht x v.1 = v.2)
    (hD : P.card ≤ 2 * (ptsOn P v).card) : P.card ≤ 2 * (ordl P).card := by
  set D := ptsOn P v
  set Q := P.filter fun x => ¬ ht x v.1 = v.2
  have hDQ : D.card + Q.card = P.card := by
    have := Finset.card_filter_add_card_filter_not (s := P) (fun x => ht x v.1 = v.2)
    simpa [D, Q, ptsOn] using this
  have hq1 : 1 ≤ Q.card := by
    obtain ⟨x, hx, hxv⟩ := hQ
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxv⟩⟩
  have hmemD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have hmemQ : ∀ p ∈ Q, p ∈ P ∧ ¬ ht p v.1 = v.2 := fun p hp => Finset.mem_filter.1 hp
  set O : Pt → Finset Pt := fun p => D.filter fun d => ptsOn P (ln p d) = {p, d}
  have hO : ∀ p ∈ Q, D.card + 1 ≤ (O p).card + Q.card := by
    intro p hp
    obtain ⟨hpP, hpv⟩ := hmemQ p hp
    have hne : ∀ d ∈ D, p ≠ d := fun d hd e => hpv (e ▸ (hmemD d hd).2)
    have hx : ∀ d ∈ D, p.1 ≠ d.1 := fun d hd => hP.ne hpP (hmemD d hd).1 (hne d hd)
    have h1 : (D.filter fun d => ¬ ptsOn P (ln p d) = {p, d}).card ≤ (Q.erase p).card := by
      refine card_le_of_rel (fun d x => x ∈ P ∧ ¬ ht x v.1 = v.2 ∧ x ≠ p ∧
        ht x (ln p d).1 = (ln p d).2) ?_ ?_
      · intro d hd
        obtain ⟨hd, hpd⟩ := Finset.mem_filter.1 hd
        by_contra hcon
        push Not at hcon
        refine hpd ?_
        ext x
        simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP, hxl⟩
          by_cases hxv : ht x v.1 = v.2
          · right
            have := (hmemD d hd).2
            by_contra hxd
            have e1 := eq_ln (hP.ne hxP (hmemD d hd).1 hxd) hxv this
            have e2 := eq_ln (hP.ne hxP (hmemD d hd).1 hxd) hxl (ht_ln_right (hx d hd))
            exact hpv (by rw [e1, ← e2]; exact ht_ln_left p d)
          · by_contra hxp
            push Not at hxp
            exact hcon x (Finset.mem_erase.2 ⟨hxp.1, Finset.mem_filter.2 ⟨hxP, hxv⟩⟩) hxP hxv
              hxp.1 hxl
        · rintro (rfl | rfl)
          exacts [⟨hpP, ht_ln_left _ _⟩, ⟨(hmemD x hd).1, ht_ln_right (hx x hd)⟩]
      · rintro d hd d' hd' x ⟨hxP, hxv, hxp, h1⟩ ⟨-, -, -, h2⟩
        have hd1 := (Finset.mem_filter.1 hd).1
        have hd2 := (Finset.mem_filter.1 hd').1
        have hpx := hP.ne hpP hxP hxp.symm
        have e1 := (eq_ln hpx (ht_ln_left p d) h1).trans (eq_ln hpx (ht_ln_left p d') h2).symm
        by_contra hdd
        have e2 := eq_ln (hP.ne (hmemD d hd1).1 (hmemD d' hd2).1 hdd) (hmemD d hd1).2
          (hmemD d' hd2).2
        have e3 := eq_ln (hP.ne (hmemD d hd1).1 (hmemD d' hd2).1 hdd) (ht_ln_right (hx d hd1))
          (by rw [e1]; exact ht_ln_right (hx d' hd2))
        exact hpv (by rw [e2, ← e3]; exact ht_ln_left p d)
    have h2 := Finset.card_filter_add_card_filter_not (s := D)
      (fun d => ptsOn P (ln p d) = {p, d})
    have h3 := Finset.card_erase_of_mem hp
    have : (O p).card = (D.filter fun d => ptsOn P (ln p d) = {p, d}).card := rfl
    omega
  have hsig : (Q.sigma O).card ≤ (ordl P).card := by
    refine card_le_of_rel (fun i v => v = ln i.1 i.2) ?_ ?_
    · rintro ⟨p, d⟩ hi
      obtain ⟨hp, hd⟩ := Finset.mem_sigma.1 hi
      obtain ⟨hd, hpts⟩ := Finset.mem_filter.1 hd
      have hpd : p ≠ d := fun e => (hmemQ p hp).2 (e ▸ (hmemD d hd).2)
      refine ⟨ln p d, mem_ordl.2 ⟨ln_mem_verts hP (hmemQ p hp).1 (hmemD d hd).1 hpd, ?_⟩, rfl⟩
      rw [hpts]; exact Finset.card_pair hpd
    · rintro ⟨p, d⟩ hi ⟨p', d'⟩ hi' w h1 h2
      obtain ⟨hp, hd⟩ := Finset.mem_sigma.1 hi
      obtain ⟨hp', hd'⟩ := Finset.mem_sigma.1 hi'
      obtain ⟨hd, hpts⟩ := Finset.mem_filter.1 hd
      obtain ⟨hd', hpts'⟩ := Finset.mem_filter.1 hd'
      simp only at h1 h2
      have e : ({p, d} : Finset Pt) = {p', d'} := by rw [← hpts, ← hpts', ← h1, ← h2]
      have hp'm : p' ∈ ({p, d} : Finset Pt) := by rw [e]; simp
      have hpm : p ∈ ({p', d'} : Finset Pt) := by rw [← e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'm hpm
      have hpp : p = p' := by
        rcases hp'm with h | h
        · exact h.symm
        · exact absurd (h ▸ (hmemD d hd).2) (hmemQ p' hp').2
      subst hpp
      have hdm : d ∈ ({p, d'} : Finset Pt) := by rw [← e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
      rcases hdm with h | h
      · exact absurd (h ▸ (hmemD d hd).2) (hmemQ p hp).2
      · rw [h]
  have hsum : Q.card * (D.card + 1 - Q.card) ≤ (Q.sigma O).card := by
    rw [Finset.card_sigma]
    calc Q.card * (D.card + 1 - Q.card) = ∑ p ∈ Q, (D.card + 1 - Q.card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Q, (O p).card := Finset.sum_le_sum fun p hp => by have := hO p hp; omega
  have hDq : Q.card ≤ D.card := by omega
  obtain ⟨x, hx⟩ : ∃ x, D.card + 1 - Q.card = x + 1 := ⟨D.card - Q.card, by omega⟩
  rw [hx] at hsum
  have : D.card + Q.card ≤ 2 * (Q.card * (x + 1)) := by
    have hd : D.card = x + Q.card := by omega
    nlinarith [Nat.mul_le_mul hq1 (Nat.zero_le x)]
  omega

/-!
## A line seen from a point of a conic set
-/

open Classical in
/-- At a point of a conic set with `K` classes, the chords from the point have their third points
on a line holding many points. -/
private theorem line_from_conic {P A : Finset Pt} (hP : Gen P) (hA : ConicSet P A) {p : Pt}
    (hp : p ∈ A)
    {K : ℕ} (hk : Covered P p K) : ∃ w : Pt, A.card ≤ K * ((ptsOn P w).card + 7) + 1 := by
  obtain ⟨hAP, hA2, q, hq0, hqA, hqP⟩ := hA
  obtain ⟨lab, h1, h2⟩ := hk
  have hpP := hAP hp
  set S := A.erase p
  have hS : S.card + 1 = A.card := Finset.card_erase_add_one hp
  have hmS : ∀ a ∈ S, a ∈ A ∧ a ≠ p := fun a ha => ⟨(Finset.mem_erase.1 ha).2,
    (Finset.mem_erase.1 ha).1⟩
  have hx : ∀ a ∈ S, p.1 ≠ a.1 := fun a ha =>
    hP.ne hpP (hAP (hmS a ha).1) (hmS a ha).2.symm
  have hV : ∀ a ∈ S, ln p a ∈ verts P := fun a ha =>
    ln_mem_verts hP hpP (hAP (hmS a ha).1) (hmS a ha).2.symm
  have three : ∀ a ∈ S, ∀ b ∈ A, ht b (ln p a).1 = (ln p a).2 → b = p ∨ b = a := by
    intro a ha b hb hbl
    by_contra hc
    push Not at hc
    have hsub : ({p, a, b} : Finset Pt) ⊆ ptsOn A (ln p a) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h | h
      · rw [h]; exact mem_ptsOn.2 ⟨hp, ht_ln_left _ _⟩
      · rw [h]; exact mem_ptsOn.2 ⟨(hmS a ha).1, ht_ln_right (hx a ha)⟩
      · rw [h]; exact mem_ptsOn.2 ⟨hb, hbl⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨p, a, b, (hmS a ha).2.symm, Ne.symm hc.1, Ne.symm hc.2, rfl⟩] at h3
    have := hA2 (ln p a)
    omega
  rcases S.eq_empty_or_nonempty with hS0 | ⟨a₀, ha₀⟩
  · exact ⟨0, by rw [hS0, Finset.card_empty] at hS; omega⟩
  have hmaps : ∀ a ∈ S, lab (ln p a) ∈ Finset.range K := fun a ha =>
    Finset.mem_range.2 (h1 _ (hV a ha) (ht_ln_left _ _))
  have hKpos : 0 < K := by
    have := hmaps a₀ ha₀; rw [Finset.mem_range] at this; omega
  obtain ⟨i0, -, hmax⟩ := (Finset.range K).exists_max_image
    (fun i => (S.filter fun a => lab (ln p a) = i).card) ⟨0, by simp [hKpos]⟩
  set F := S.filter fun a => lab (ln p a) = i0
  have hFS : ∀ a ∈ F, a ∈ S ∧ lab (ln p a) = i0 := fun a ha => Finset.mem_filter.1 ha
  have hcard : S.card ≤ F.card * K := by
    have := Finset.card_le_mul_card_image_of_maps_to hmaps F.card fun i hi => hmax i hi
    rw [Finset.card_range] at this
    linarith [mul_comm K F.card]
  rcases h2 i0 with h3 | ⟨c, hc0, hcp, h3⟩
  · -- a single line: at most one point of `A` besides `p`
    have : F.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      have e := h3 _ (hV a (hFS a ha).1) (ht_ln_left _ _) (hFS a ha).2 _ (hV b (hFS b hb).1)
        (ht_ln_left _ _) (hFS b hb).2
      rcases three a (hFS a ha).1 b (hmS b (hFS b hb).1).1 (by
        rw [e]; exact ht_ln_right (hx b (hFS b hb).1)) with h | h
      · exact absurd h (hmS b (hFS b hb).1).2
      · exact h.symm
    exact ⟨0, by nlinarith⟩
  by_cases hF7 : F.card ≤ 6
  · exact ⟨0, by nlinarith⟩
  push Not at hF7
  have hcF : ∀ a ∈ F, (ptsOn P (ln p a)).card = 3 ∧ ∀ x ∈ ptsOn P (ln p a), cub c x = 0 :=
    fun a ha => h3 _ (hV a (hFS a ha).1) (ht_ln_left _ _) (hFS a ha).2
  have hca : ∀ a ∈ F, cub c a = 0 := fun a ha =>
    (hcF a ha).2 a (mem_ptsOn.2 ⟨hAP (hmS a (hFS a ha).1).1, ht_ln_right (hx a (hFS a ha).1)⟩)
  obtain ⟨l, hl, hcl⟩ := conic_dvd (A := F) (hP.subset fun a ha => hAP (hmS a (hFS a ha).1).1)
    (fun w => (Finset.card_le_card (ptsOn_mono (fun a ha => (hmS a (hFS a ha).1).1) w)).trans
      (hA2 w)) hq0 (fun a ha => hqA a (hmS a (hFS a ha).1).1) (f := cub c) ⟨c, fun _ => rfl⟩ hca
    (by omega)
  have hl0 : ∃ x, l x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hc0 (cub_eq_zero fun x => by rw [hcl, hc x, mul_zero])
  obtain ⟨w, hw⟩ := card_lin_zero hP hl hl0
  refine ⟨w, ?_⟩
  have hFz : F.card ≤ (P.filter fun x => l x = 0).card := by
    refine card_le_of_rel (fun a z => z ∈ P ∧ z ≠ p ∧ ht z (ln p a).1 = (ln p a).2) ?_ ?_
    · intro a ha
      obtain ⟨z, hz, hzp, hza, -⟩ := exists_third (hcF a ha).1 (mem_ptsOn.2 ⟨hpP, ht_ln_left p a⟩)
        (mem_ptsOn.2 ⟨hAP (hmS a (hFS a ha).1).1, ht_ln_right (hx a (hFS a ha).1)⟩)
        (hmS a (hFS a ha).1).2.symm
      obtain ⟨hzP, hzl⟩ := mem_ptsOn.1 hz
      have hzA : z ∉ A := fun h => by
        rcases three a (hFS a ha).1 z h hzl with h' | h'
        exacts [hzp h', hza h']
      have hcz := (hcF a ha).2 z hz
      rw [hcl] at hcz
      exact ⟨z, Finset.mem_filter.2 ⟨hzP, (mul_eq_zero.1 hcz).resolve_left
        fun h => hzA (hqP z hzP h)⟩, hzP, hzp, hzl⟩
    · rintro a ha b hb z ⟨hzP, hzp, g1⟩ ⟨-, -, g2⟩
      have hpz := hP.ne hpP hzP (Ne.symm hzp)
      have e := (eq_ln hpz (ht_ln_left p a) g1).trans (eq_ln hpz (ht_ln_left p b) g2).symm
      rcases three a (hFS a ha).1 b (hmS b (hFS b hb).1).1 (by
        rw [e]; exact ht_ln_right (hx b (hFS b hb).1)) with h | h
      · exact absurd h (hmS b (hFS b hb).1).2
      · exact h.symm
  nlinarith

/-!
## Chords of a conic set and points of a line
-/

open Classical in
/-- For a point `a` of a set `A` without collinear triples, off the line `v`: the points of
`D ⊆ v` whose line to `a` meets `A` only at `a`, and the other points of `A` whose chord with `a`
misses `D`, satisfy `singles + |A| - 1 = |D| + free`. -/
private theorem singles_free {A D : Finset Pt} (hA : ∀ w, (ptsOn A w).card ≤ 2) (hG : Gen (A ∪ D))
    {v : Pt} (hD : ∀ d ∈ D, ht d v.1 = v.2) (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) {a : Pt}
    (ha : a ∈ A) :
    (D.filter fun d => ∀ b ∈ A, ht b (ln a d).1 = (ln a d).2 → b = a).card + (A.card - 1) =
      D.card + ((A.erase a).filter fun b => ∀ d ∈ D, ¬ ht d (ln a b).1 = (ln a b).2).card := by
  have hx : ∀ {x y : Pt}, x ∈ A ∪ D → y ∈ A ∪ D → x ≠ y → x.1 ≠ y.1 := fun h1 h2 h3 =>
    hG (by exact_mod_cast h1) (by exact_mod_cast h2) |>.mt h3
  have haD : ∀ d ∈ D, a ≠ d := fun d hd e => hAv a ha (e ▸ hD d hd)
  have hAD : ∀ d ∈ D, a ∈ A ∪ D ∧ d ∈ A ∪ D := fun d hd =>
    ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hd⟩
  -- chords from `a` through `D` correspond to the points of `D` whose line meets `A` twice
  set Ch := (A.erase a).filter fun b => ∃ d ∈ D, ht d (ln a b).1 = (ln a b).2
  set Sg := D.filter fun d => ∀ b ∈ A, ht b (ln a d).1 = (ln a d).2 → b = a
  set Fr := (A.erase a).filter fun b => ∀ d ∈ D, ¬ ht d (ln a b).1 = (ln a b).2
  have h1 : Ch.card + Fr.card = (A.erase a).card := by
    have := Finset.card_filter_add_card_filter_not (s := A.erase a)
      (fun b => ∃ d ∈ D, ht d (ln a b).1 = (ln a b).2)
    simpa [Ch, Fr] using this
  set NS := D.filter fun d => ¬ ∀ b ∈ A, ht b (ln a d).1 = (ln a d).2 → b = a
  have h0 : Sg.card + NS.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D)
      (fun d => ∀ b ∈ A, ht b (ln a d).1 = (ln a d).2 → b = a)
  -- two points of `D` on one line through `a` coincide
  have uD : ∀ d ∈ D, ∀ d' ∈ D, ln a d = ln a d' → d = d' := by
    intro d hd d' hd' e
    by_contra hdd
    have e1 := eq_ln (hx (hAD d hd).2 (hAD d' hd').2 hdd) (hD d hd) (hD d' hd')
    have e2 := eq_ln (hx (hAD d hd).2 (hAD d' hd').2 hdd)
      (ht_ln_right (hx (hAD d hd).1 (hAD d hd).2 (haD d hd)))
      (by rw [e]; exact ht_ln_right (hx (hAD d' hd').1 (hAD d' hd').2 (haD d' hd')))
    exact hAv a ha (by rw [e1, ← e2]; exact ht_ln_left a d)
  -- two points of `A` other than `a` on one line through `a` coincide
  have uA : ∀ b ∈ A, ∀ b' ∈ A, b ≠ a → b' ≠ a → ht b' (ln a b).1 = (ln a b).2 → b = b' := by
    intro b hb b' hb' hba hba' hl
    by_contra hbb
    have hxa := hx (Finset.mem_union_left D ha) (Finset.mem_union_left D hb) (Ne.symm hba)
    have : ({a, b, b'} : Finset Pt) ⊆ ptsOn A (ln a b) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [mem_ptsOn.2 ⟨ha, ht_ln_left _ _⟩, mem_ptsOn.2 ⟨hb, ht_ln_right hxa⟩,
        mem_ptsOn.2 ⟨hb', hl⟩]
    have h5 := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨a, b, b', Ne.symm hba, Ne.symm hba', hbb, rfl⟩] at h5
    have := hA (ln a b)
    omega
  have h3 : NS.card = Ch.card := by
    refine le_antisymm ?_ ?_
    · refine card_le_of_rel (fun d b => b ∈ A ∧ b ≠ a ∧ ht b (ln a d).1 = (ln a d).2) ?_ ?_
      · intro d hd
        obtain ⟨hdD, hd'⟩ := Finset.mem_filter.1 hd
        push Not at hd'
        obtain ⟨b, hb, hbl, hba⟩ := hd'
        have hxa := hx (Finset.mem_union_left D ha) (Finset.mem_union_left D hb) (Ne.symm hba)
        have e : ln a d = ln a b := eq_ln hxa (ht_ln_left a d) hbl
        exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hba, hb⟩, d, hdD, by
          rw [← e]; exact ht_ln_right (hx (hAD d hdD).1 (hAD d hdD).2 (haD d hdD))⟩, hb, hba, hbl⟩
      · rintro d hd d' hd' b ⟨hb, hba, h1⟩ ⟨-, -, h2⟩
        have hxa := hx (Finset.mem_union_left D ha) (Finset.mem_union_left D hb) (Ne.symm hba)
        exact uD d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1
          ((eq_ln hxa (ht_ln_left a d) h1).trans (eq_ln hxa (ht_ln_left a d') h2).symm)
    · refine card_le_of_rel (fun b d => d ∈ D ∧ ht d (ln a b).1 = (ln a b).2) ?_ ?_
      · intro b hb
        obtain ⟨hbA, d, hdD, hdl⟩ := Finset.mem_filter.1 hb
        obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hbA
        have e : ln a b = ln a d :=
          eq_ln (hx (hAD d hdD).1 (hAD d hdD).2 (haD d hdD)) (ht_ln_left a b) hdl
        refine ⟨d, Finset.mem_filter.2 ⟨hdD, ?_⟩, hdD, hdl⟩
        push Not
        exact ⟨b, hb, by rw [← e]; exact ht_ln_right (hx (Finset.mem_union_left D ha)
          (Finset.mem_union_left D hb) (Ne.symm hba)), hba⟩
      · rintro b hb b' hb' d ⟨hdD, h1⟩ ⟨-, h2⟩
        obtain ⟨hba, hbA⟩ := Finset.mem_erase.1 (Finset.mem_filter.1 hb).1
        obtain ⟨hba', hbA'⟩ := Finset.mem_erase.1 (Finset.mem_filter.1 hb').1
        have hxd := hx (hAD d hdD).1 (hAD d hdD).2 (haD d hdD)
        have e := (eq_ln hxd (ht_ln_left a b) h1).trans (eq_ln hxd (ht_ln_left a b') h2).symm
        refine uA b hbA b' hbA' hba hba' ?_
        rw [e]; exact ht_ln_right (hx (Finset.mem_union_left D ha)
          (Finset.mem_union_left D hbA') (Ne.symm hba'))
  have h2 : Sg.card + Ch.card = D.card := by omega
  have h4 := Finset.card_erase_of_mem ha
  omega

open Classical in
/-- A conic set of `P` relative to the line `v`: the points of `P` on the conic outside `A` lie on
`v`, and at most two points of `P` on `v` lie on the conic. -/
private def ConicSetOn (P A : Finset Pt) (v : Pt) : Prop :=
  A ⊆ P ∧ (∀ w, (ptsOn A w).card ≤ 2) ∧ ∃ q : Fin 6 → ℝ, q ≠ 0 ∧ (∀ a ∈ A, quad q a = 0) ∧
    (∀ a ∈ P, quad q a = 0 → a ∈ A ∨ ht a v.1 = v.2) ∧
    ((ptsOn P v).filter fun d => quad q d = 0).card ≤ 2

open Classical in
/-- A point off a conic set and off a line, with class number `K`: all but `7 K` points of the
line see the point along a line whose third point is off the conic and off the line. -/
private theorem off_bound {P A : Finset Pt} (hP : Gen P) {v : Pt} (hA : ConicSetOn P A v)
    {e : Pt} (he : e ∈ P) (heA : e ∉ A)
    (hev : ¬ ht e v.1 = v.2) {K : ℕ} (hk : Covered P e K) :
    (ptsOn P v).card ≤ 7 * K + (P.filter fun x => x ∉ A ∧ ¬ ht x v.1 = v.2).card := by
  obtain ⟨hAP, hA2, q, hq0, hqA, hqP, hqv⟩ := hA
  obtain ⟨lab, h1, h2⟩ := hk
  set D := ptsOn P v
  set E := P.filter fun x => x ∉ A ∧ ¬ ht x v.1 = v.2
  have hmemD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have hne : ∀ d ∈ D, e ≠ d := fun d hd h => hev (h ▸ (hmemD d hd).2)
  have hx : ∀ d ∈ D, e.1 ≠ d.1 := fun d hd => hP.ne he (hmemD d hd).1 (hne d hd)
  have hV : ∀ d ∈ D, ln e d ∈ verts P := fun d hd => ln_mem_verts hP he (hmemD d hd).1 (hne d hd)
  have uniq : ∀ d ∈ D, ∀ d' ∈ D, ln e d = ln e d' → d = d' := by
    intro d hd d' hd' h
    by_contra hdd
    have e1 := eq_ln (hP.ne (hmemD d hd).1 (hmemD d' hd').1 hdd) (hmemD d hd).2 (hmemD d' hd').2
    have e2 := eq_ln (hP.ne (hmemD d hd).1 (hmemD d' hd').1 hdd) (ht_ln_right (hx d hd))
      (by rw [h]; exact ht_ln_right (hx d' hd'))
    exact hev (by rw [e1, ← e2]; exact ht_ln_left e d)
  -- the good points: the line through `e` has exactly three points, the third in `E`
  set Dg := D.filter fun d => ∃ y ∈ E, y ≠ e ∧ ht y (ln e d).1 = (ln e d).2
  have hDg : Dg.card ≤ E.card := by
    refine card_le_of_rel (fun d y => y ∈ P ∧ y ≠ e ∧ ht y (ln e d).1 = (ln e d).2) ?_ ?_
    · intro d hd
      obtain ⟨-, y, hy, hye, hyl⟩ := Finset.mem_filter.1 hd
      exact ⟨y, hy, (Finset.mem_filter.1 hy).1, hye, hyl⟩
    · rintro d hd d' hd' y ⟨hyP, hye, h1⟩ ⟨-, -, h2⟩
      have hey := hP.ne he hyP (Ne.symm hye)
      exact uniq d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1
        ((eq_ln hey (ht_ln_left e d) h1).trans (eq_ln hey (ht_ln_left e d') h2).symm)
  set Db := D.filter fun d => ¬ ∃ y ∈ E, y ≠ e ∧ ht y (ln e d).1 = (ln e d).2
  have hsplit : Dg.card + Db.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D)
      (fun d => ∃ y ∈ E, y ≠ e ∧ ht y (ln e d).1 = (ln e d).2)
  have hmaps : ∀ d ∈ Db, lab (ln e d) ∈ Finset.range K := fun d hd =>
    Finset.mem_range.2 (h1 _ (hV d (Finset.mem_filter.1 hd).1) (ht_ln_left _ _))
  have hfib : ∀ i ∈ Finset.range K, (Db.filter fun d => lab (ln e d) = i).card ≤ 7 := by
    intro i _
    set F := Db.filter fun d => lab (ln e d) = i
    have hF : ∀ d ∈ F, d ∈ D ∧ (¬ ∃ y ∈ E, y ≠ e ∧ ht y (ln e d).1 = (ln e d).2) ∧
        lab (ln e d) = i := fun d hd => by
      obtain ⟨hd, hl⟩ := Finset.mem_filter.1 hd
      obtain ⟨hd, hn⟩ := Finset.mem_filter.1 hd
      exact ⟨hd, hn, hl⟩
    rcases h2 i with h3 | ⟨c, hc0, hce, h3⟩
    · refine le_trans (Finset.card_le_one.2 fun d hd d' hd' => uniq d (hF d hd).1 d' (hF d' hd').1
        (h3 _ (hV d (hF d hd).1) (ht_ln_left _ _) (hF d hd).2.2 _ (hV d' (hF d' hd').1)
          (ht_ln_left _ _) (hF d' hd').2.2)) (by norm_num)
    · by_contra hlt
      push Not at hlt
      set Y := A.filter fun y => y ≠ e ∧ ∃ d ∈ F, ht y (ln e d).1 = (ln e d).2
      have hYF : F.card ≤ Y.card := by
        refine card_le_of_rel (fun d y => y ∈ P ∧ y ≠ e ∧ ht y (ln e d).1 = (ln e d).2) ?_ ?_
        · intro d hd
          obtain ⟨hdD, hn, hl⟩ := hF d hd
          obtain ⟨c3, h4⟩ := h3 _ (hV d hdD) (ht_ln_left _ _) hl
          obtain ⟨y, hy, hye, hyd, -⟩ := exists_third c3 (mem_ptsOn.2 ⟨he, ht_ln_left e d⟩)
            (mem_ptsOn.2 ⟨(hmemD d hdD).1, ht_ln_right (hx d hdD)⟩) (hne d hdD)
          obtain ⟨hyP, hyl⟩ := mem_ptsOn.1 hy
          have hyv : ¬ ht y v.1 = v.2 := by
            intro hyv
            have e1 := eq_ln (hP.ne hyP (hmemD d hdD).1 hyd) hyv (hmemD d hdD).2
            have e2 := eq_ln (hP.ne hyP (hmemD d hdD).1 hyd) hyl (ht_ln_right (hx d hdD))
            exact hev (by rw [e1, ← e2]; exact ht_ln_left e d)
          have hyA : y ∈ A := by
            by_contra hyA
            exact hn ⟨y, Finset.mem_filter.2 ⟨hyP, hyA, hyv⟩, hye, hyl⟩
          exact ⟨y, Finset.mem_filter.2 ⟨hyA, hye, d, hd, hyl⟩, hyP, hye, hyl⟩
        · rintro d hd d' hd' y ⟨hyP, hye, g1⟩ ⟨-, -, g2⟩
          have hey := hP.ne he hyP (Ne.symm hye)
          exact uniq d (hF d hd).1 d' (hF d' hd').1
            ((eq_ln hey (ht_ln_left e d) g1).trans (eq_ln hey (ht_ln_left e d') g2).symm)
      have hYA : Y ⊆ A := Finset.filter_subset _ _
      have hcY : ∀ y ∈ Y, cub c y = 0 := by
        intro y hy
        obtain ⟨hyA, hye, d, hd, hyl⟩ := Finset.mem_filter.1 hy
        exact (h3 _ (hV d (hF d hd).1) (ht_ln_left _ _) (hF d hd).2.2).2 y
          (mem_ptsOn.2 ⟨hAP hyA, hyl⟩)
      obtain ⟨l, hl, hcl⟩ := conic_dvd (A := Y) (hP.subset fun y hy => hAP (hYA hy))
        (fun w => (Finset.card_le_card (ptsOn_mono hYA w)).trans (hA2 w)) hq0
        (fun y hy => hqA y (hYA hy)) (f := cub c) ⟨c, fun _ => rfl⟩ hcY (by omega)
      have hqd : ∀ d ∈ F, quad q d ≠ 0 → l d = 0 := by
        intro d hd hqd0
        have hdD := (hF d hd).1
        have h5 : cub c d = 0 := (h3 _ (hV d hdD) (ht_ln_left _ _) (hF d hd).2.2).2 d
          (mem_ptsOn.2 ⟨(hmemD d hdD).1, ht_ln_right (hx d hdD)⟩)
        rw [hcl] at h5
        exact (mul_eq_zero.1 h5).resolve_left hqd0
      set F' := F.filter fun d => quad q d ≠ 0
      have hF' : 1 < F'.card := by
        have h1 : F'.card + (F.filter fun d => ¬ quad q d ≠ 0).card = F.card :=
          Finset.card_filter_add_card_filter_not (s := F) (fun d => quad q d ≠ 0)
        have h2 : (F.filter fun d => ¬ quad q d ≠ 0).card ≤ 2 := by
          refine le_trans (Finset.card_le_card fun d hd => ?_) hqv
          obtain ⟨hd, hq⟩ := Finset.mem_filter.1 hd
          exact Finset.mem_filter.2 ⟨(hF d hd).1, not_not.1 hq⟩
        omega
      obtain ⟨d1, hd1', d2, hd2', hd12⟩ := Finset.one_lt_card.1 hF'
      have hd1 := (Finset.mem_filter.1 hd1').1
      have hd2 := (Finset.mem_filter.1 hd2').1
      obtain ⟨t, ht⟩ := hl.of_line
        (hP.ne (hmemD d1 (hF d1 hd1).1).1 (hmemD d2 (hF d2 hd2).1).1 hd12)
        (lnf_eq_zero.2 (hmemD d1 (hF d1 hd1).1).2) (lnf_eq_zero.2 (hmemD d2 (hF d2 hd2).1).2)
        (hqd d1 hd1 (Finset.mem_filter.1 hd1').2) (hqd d2 hd2 (Finset.mem_filter.1 hd2').2)
      have h6 := hce
      rw [hcl, ht] at h6
      have hqe : quad q e ≠ 0 := fun h => (hqP e he h).elim heA hev
      have hve : lnf v e ≠ 0 := fun h => hev (lnf_eq_zero.1 h)
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 h6 with h | h
        · exact absurd h hqe
        · exact (mul_eq_zero.1 h).resolve_left hve
      exact hc0 (cub_eq_zero fun x => by rw [hcl, ht, ht0, mul_zero, mul_zero])
  have hDb := Finset.card_le_mul_card_image_of_maps_to hmaps 7 hfib
  rw [Finset.card_range] at hDb
  omega

open Classical in
/-- With a conic set and a line, the points off both are few when they are at most half as many
as the points of the line. -/
private theorem off_small {P A : Finset Pt} (hP : Gen P) {v : Pt} (hA : ConicSetOn P A v)
    {k : Pt → ℕ} (hcov : ∀ p ∈ P, Covered P p (k p))
    (hsum : ∑ p ∈ P, k p ≤ 6085 * P.card)
    (hE : 2 * (P.filter fun x => x ∉ A ∧ ¬ ht x v.1 = v.2).card ≤ (ptsOn P v).card) :
    (P.filter fun x => x ∉ A ∧ ¬ ht x v.1 = v.2).card * (ptsOn P v).card ≤ 85190 * P.card := by
  set E := P.filter fun x => x ∉ A ∧ ¬ ht x v.1 = v.2
  have h1 : ∀ e ∈ E, (ptsOn P v).card ≤ 14 * k e := by
    intro e he
    obtain ⟨heP, heA, hev⟩ := Finset.mem_filter.1 he
    have h2 : (ptsOn P v).card ≤ 7 * k e + E.card := off_bound hP hA heP heA hev (hcov e heP)
    omega
  calc E.card * (ptsOn P v).card = ∑ e ∈ E, (ptsOn P v).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ E, 14 * k e := Finset.sum_le_sum h1
    _ = 14 * ∑ e ∈ E, k e := by rw [Finset.mul_sum]
    _ ≤ 14 * ∑ p ∈ P, k p := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
        (Finset.filter_subset _ _))
    _ ≤ 85190 * P.card := by omega

/-!
## The cubic made of a conic and a line
-/

/-- The coefficients of the product of the quadratic `quad q` and the equation of the line `v`. -/
private noncomputable def qlCub (q : Fin 6 → ℝ) (v : Pt) : Fin 10 → ℝ :=
  ![-v.2 * q 0, -v.2 * q 1 + -v.1 * q 0, -v.2 * q 2 + q 0, -v.2 * q 3 + -v.1 * q 1,
    -v.2 * q 4 + -v.1 * q 2 + q 1, -v.2 * q 5 + q 2, -v.1 * q 3, -v.1 * q 4 + q 3,
    -v.1 * q 5 + q 4, q 5]

private theorem cub_qlCub (q : Fin 6 → ℝ) (v p : Pt) : cub (qlCub q v) p = quad q p * lnf v p := by
  simp only [cub, quad, lnf, qlCub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- When `s = s'` in the configuration, the tangent at `s` passes through the second point of the
tangent at `p`. -/
private theorem xpt_on_tangent' {P : Finset Pt} (hP : Gen P) {c : Fin 10 → ℝ}
    {p q q' a a' s s' : Pt}
    (hN : Nice c p) (hs : gy c s ≠ 0) (h : Cfg P p q q' a a' s s') (hss : s = s')
    (hC1 : (ln q a).1 ≠ tslope c s)
    (fq : cub c q = 0) (fq' : cub c q' = 0) (fa : cub c a = 0) (fa' : cub c a' = 0)
    (fs : cub c s = 0) :
    ht (xpt c p) (tline c s).1 = (tline c s).2 := by
  subst hss
  have T1 := h.T1
  have T2 := h.T2
  have T3 := h.T3
  have T4 := h.T4
  have hx : ∀ {x y : Pt}, x ∈ P → y ∈ P → x ≠ y → x.1 ≠ y.1 := fun h1 h2 h3 => hP.ne h1 h2 h3
  have ha0 : gx c s + tslope c s * gy c s = 0 := by unfold tslope; field_simp; ring
  have r3 : lnf (tline c s) s = 0 := by simp only [lnf, tline]; ring
  obtain ⟨l, hl⟩ := tangent_grid2 hN.1 hN.tangent (R1 := ln p q) (R2 := ln p a)
    (R3 := tline c s) (C1 := ln q a) (C2 := ln q' a') (x11 := q) (x12 := q') (x21 := a)
    (x22 := a') (x31 := s) (x32 := s)
    (lnf_eq_zero.2 (T1.on_mid hP)) (lnf_eq_zero.2 T1.2.2.2.2.2.2.1) (lnf_ln_left _ _)
    (lnf_eq_zero.2 (T2.on_mid hP)) (lnf_eq_zero.2 T2.2.2.2.2.2.2.1) (lnf_ln_left _ _)
    r3 r3 rfl ha0 hC1 rfl
    (lnf_ln_left _ _) (lnf_eq_zero.2 (T3.on_mid hP)) (lnf_eq_zero.2 T3.2.2.2.2.2.2.1)
    (lnf_ln_left _ _) (lnf_eq_zero.2 (T4.on_mid hP)) (lnf_eq_zero.2 T4.2.2.2.2.2.2.1)
    (hx T1.2.1 T2.2.1 h.aq.symm) (hx T1.2.1 T3.2.2.1 T3.2.2.2.2.1.symm)
    (hx T2.2.1 T3.2.2.1 T3.2.2.2.2.2.1)
    (hx T1.2.2.1 T2.2.2.1 h.a'q'.symm) (hx T1.2.2.1 T4.2.2.1 T4.2.2.2.2.1.symm)
    (hx T2.2.2.1 T4.2.2.1 T4.2.2.2.2.2.1)
    (lnf_ne (h.F4 hP)) (lnf_ne (h.F5 hP)) (lnf_ne (h.F6 hP)) (lnf_ne (h.F7 hP))
    fq fq' fa fa' fs fs
  exact lnf_eq_zero.1 (hN.grid_end (lnf_ln_left _ _) (lnf_ln_left _ _) hl).2

private theorem gx_qlCub (q : Fin 6 → ℝ) (v s : Pt) :
    gx (qlCub q v) s = (q 1 + 2 * q 3 * s.1 + q 4 * s.2) * lnf v s + quad q s * (-v.1) := by
  simp only [gx, quad, lnf, qlCub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem gy_qlCub (q : Fin 6 → ℝ) (v s : Pt) :
    gy (qlCub q v) s = (q 2 + q 4 * s.1 + 2 * q 5 * s.2) * lnf v s + quad q s := by
  simp only [gy, quad, lnf, qlCub, Matrix.cons_val]
  ring

/-- At most two points of a set without collinear triples on a conic have their tangent through a
point off the conic. -/
private theorem card_conic_polar {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hq : ∀ a ∈ A, quad q a = 0) {v X : Pt} (hX : quad q X ≠ 0) {S : Finset Pt}
    (hSA : S ⊆ A) (hS : ∀ s ∈ S, gy (qlCub q v) s ≠ 0 ∧ lnf v s ≠ 0 ∧
      ht X (tline (qlCub q v) s).1 = (tline (qlCub q v) s).2) : S.card ≤ 2 := by
  set b0 := q 1 * X.1 + q 2 * X.2 + 2 * q 0
  set b1 := 2 * q 3 * X.1 + q 4 * X.2 + q 1
  set b2 := q 4 * X.1 + 2 * q 5 * X.2 + q 2
  have key : ∀ s ∈ S, b0 + b1 * s.1 + b2 * s.2 = 0 := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hS s hs
    have hpol := polar_of_tline h1 h3
    have hqs := hq s (hSA hs)
    rw [gx_qlCub, gy_qlCub, hqs] at hpol
    have : lnf v s * (b0 + b1 * s.1 + b2 * s.2) = 0 := by
      simp only [quad] at hqs
      linear_combination hpol + 2 * lnf v s * hqs
    exact (mul_eq_zero.1 this).resolve_left h2
  by_cases hb2 : b2 = 0
  · by_cases hb1 : b1 = 0
    · by_cases hb0 : b0 = 0
      · exfalso
        apply hX
        simp only [quad]
        linear_combination (X.1 * hb1 + X.2 * hb2 + hb0) / 2
      · rcases S.eq_empty_or_nonempty with h | ⟨s, hs⟩
        · rw [h]; simp
        · exact absurd (by have := key s hs; rw [hb1, hb2] at this; simpa using this) hb0
    · have : S.card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
        refine hG (by exact_mod_cast hSA hs) (by exact_mod_cast hSA ht) ?_
        have e1 := key s hs
        have e2 := key t ht
        rw [hb2] at e1 e2
        have : b1 * (s.1 - t.1) = 0 := by linear_combination e1 - e2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb1)
      omega
  · refine le_trans (Finset.card_le_card (t := ptsOn A (-b1 / b2, -b0 / b2)) fun s hs => ?_)
      (hA _)
    refine mem_ptsOn.2 ⟨hSA hs, ?_⟩
    have := key s hs
    simp only [ht]
    field_simp
    linear_combination this

open Classical in
/-- A set without collinear triples on a conic containing a line has at most five points. -/
private theorem card_le_of_line_in_conic {A : Finset Pt} (hG : Gen A)
    (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hq0 : q ≠ 0) (hq : ∀ a ∈ A, quad q a = 0) {w : Pt}
    (hw : ∀ t : ℝ, quad q (t, w.1 * t + w.2) = 0) : A.card ≤ 5 := by
  have l1 : lnf w (0, w.1 * 0 + w.2) = 0 := by simp [lnf]
  have l2 : lnf w (1, w.1 * 1 + w.2) = 0 := by simp [lnf]
  have l3 : lnf w (2, w.1 * 2 + w.2) = 0 := by simp [lnf]
  obtain ⟨g, hg, e⟩ := (show IsQuad (quad q) from ⟨q, fun _ => rfl⟩).of_line
    (p := (0, w.1 * 0 + w.2)) (q := (1, w.1 * 1 + w.2)) (r := (2, w.1 * 2 + w.2)) (v := w)
    (by norm_num) (by norm_num) (by norm_num) l1 l2 l3 (hw 0) (hw 1) (hw 2)
  have hg0 : ∃ x, g x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq0 (quad_eq_zero fun x => by rw [e x, hc x, mul_zero])
  obtain ⟨w', hw'⟩ := card_lin_zero hG hg hg0
  have hsub : A ⊆ ptsOn A w ∪ A.filter fun x => g x = 0 := by
    intro x hx
    have := hq x hx
    rw [e] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Finset.mem_union_left _ (mem_ptsOn.2 ⟨hx, lnf_eq_zero.1 h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := hA w
  have := hA w'
  omega

private theorem s2_qlCub (q : Fin 6 → ℝ) (v p : Pt) (m : ℝ) :
    s2 (qlCub q v) p m = (q 3 + q 4 * m + q 5 * m ^ 2) * lnf v p +
      ((q 1 + 2 * q 3 * p.1 + q 4 * p.2) + m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2)) * (m - v.1) := by
  simp only [s2, lnf, qlCub, Matrix.cons_val]
  ring

private theorem s3_qlCub (q : Fin 6 → ℝ) (v : Pt) (m : ℝ) :
    s3 (qlCub q v) m = (q 3 + q 4 * m + q 5 * m ^ 2) * (m - v.1) := by
  simp only [s3, qlCub, Matrix.cons_val]
  ring

/-- Points of a large conic set off the line, with a non-vertical tangent not parallel to the
line, are nice points of the cubic made of the conic and the line. -/
private theorem nice_ql {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hq0 : q ≠ 0) (hq : ∀ a ∈ A, quad q a = 0) (hcard : 6 ≤ A.card) {v p : Pt}
    (hp : p ∈ A) (hlp : lnf v p ≠ 0) (hqy : q 2 + q 4 * p.1 + 2 * q 5 * p.2 ≠ 0)
    (hm : tslope (qlCub q v) p ≠ v.1) : Nice (qlCub q v) p := by
  have hqp := hq p hp
  set m := tslope (qlCub q v) p
  have hgy : gy (qlCub q v) p ≠ 0 := by
    rw [gy_qlCub, hqp, add_zero]; exact mul_ne_zero hqy hlp
  have hL : (q 1 + 2 * q 3 * p.1 + q 4 * p.2) + m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2) = 0 := by
    have := tangent_of_gy hgy
    rw [gx_qlCub, gy_qlCub, hqp] at this
    have : lnf v p * ((q 1 + 2 * q 3 * p.1 + q 4 * p.2) +
        m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2)) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left hlp
  have hQ : q 3 + q 4 * m + q 5 * m ^ 2 ≠ 0 := by
    intro hQ
    have hline : ∀ t : ℝ, quad q (t, m * t + (p.2 - m * p.1)) = 0 := by
      intro t
      have : quad q (t, m * t + (p.2 - m * p.1)) = quad q p +
          (t - p.1) * ((q 1 + 2 * q 3 * p.1 + q 4 * p.2) + m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2)) +
          (t - p.1) ^ 2 * (q 3 + q 4 * m + q 5 * m ^ 2) := by
        simp only [quad]; ring
      rw [this, hqp, hL, hQ]; ring
    have := card_le_of_line_in_conic hG hA hq0 hq (w := (m, p.2 - m * p.1)) hline
    omega
  refine ⟨by rw [cub_qlCub, hqp, zero_mul], hgy, ?_, ?_⟩
  · rw [s2_qlCub, hL, zero_mul, add_zero]; exact mul_ne_zero hQ hlp
  · rw [s3_qlCub]; exact mul_ne_zero hQ (sub_ne_zero.2 hm)

/-- Points of a set with distinct abscissas and no three collinear points, on an affine line given
by an equation, number at most two. -/
private theorem card_lin_le_two {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {b0 b1 b2 : ℝ} (hb : b1 ≠ 0 ∨ b2 ≠ 0) {S : Finset Pt} (hSA : S ⊆ A)
    (hS : ∀ s ∈ S, b0 + b1 * s.1 + b2 * s.2 = 0) : S.card ≤ 2 := by
  by_cases hb2 : b2 = 0
  · have hb1 : b1 ≠ 0 := hb.resolve_right (not_not.2 hb2)
    have : S.card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
      refine hG (by exact_mod_cast hSA hs) (by exact_mod_cast hSA ht) ?_
      have e1 := hS s hs
      have e2 := hS t ht
      rw [hb2] at e1 e2
      have : b1 * (s.1 - t.1) = 0 := by linear_combination e1 - e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb1)
    omega
  · refine le_trans (Finset.card_le_card (t := ptsOn A (-b1 / b2, -b0 / b2)) fun s hs => ?_)
      (hA _)
    refine mem_ptsOn.2 ⟨hSA hs, ?_⟩
    have := hS s hs
    simp only [ht]
    field_simp
    linear_combination this

open Classical in
/-- In a conic set with at least six points, at most two points have a vertical tangent. -/
private theorem card_vert_conic {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hq0 : q ≠ 0) (hq : ∀ a ∈ A, quad q a = 0) (hcard : 3 ≤ A.card) :
    (A.filter fun p => q 2 + q 4 * p.1 + 2 * q 5 * p.2 = 0).card ≤ 2 := by
  by_cases hb : q 4 ≠ 0 ∨ 2 * q 5 ≠ 0
  · exact card_lin_le_two hG hA hb (Finset.filter_subset _ _) fun s hs =>
      (Finset.mem_filter.1 hs).2
  push Not at hb
  obtain ⟨h4, h5⟩ := hb
  have h5' : q 5 = 0 := by linarith
  by_cases h2 : q 2 = 0
  · exfalso
    -- the conic only depends on the abscissa
    have hx : ∀ a ∈ A, q 0 + q 1 * a.1 + q 3 * a.1 ^ 2 = 0 := fun a ha => by
      have := hq a ha
      simp only [quad, h2, h4, h5'] at this
      linarith
    obtain ⟨B3, hB3, hB3c⟩ := Finset.exists_subset_card_eq hcard
    have e3 := B3.equivFinOfCardEq hB3c
    set x : Fin 3 → Pt := fun i => (e3.symm i : Pt)
    have hxA : ∀ i, x i ∈ A := fun i => hB3 (e3.symm i).2
    have hne : ∀ i j, i ≠ j → (x i).1 ≠ (x j).1 := fun i j h e =>
      h (e3.symm.injective (Subtype.ext (hG (by exact_mod_cast hxA i) (by exact_mod_cast hxA j) e)))
    obtain ⟨a0, a1, a3⟩ := poly2_zero (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide)) (hx _ (hxA 0)) (hx _ (hxA 1)) (hx _ (hxA 2))
    exact hq0 (by ext i; fin_cases i <;> simp [*])
  · have : (A.filter fun p => q 2 + q 4 * p.1 + 2 * q 5 * p.2 = 0) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
      have := (Finset.mem_filter.1 hp).2
      rw [h4, h5'] at this
      exact h2 (by simpa using this)
    rw [this]; simp

open Classical in
/-- In a conic set with at least six points, off the line `v`, at most two points have a tangent
parallel to `v`. -/
private theorem card_par_conic {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hq0 : q ≠ 0) (hq : ∀ a ∈ A, quad q a = 0) (hcard : 6 ≤ A.card) {v : Pt}
    (hAv : ∀ a ∈ A, lnf v a ≠ 0) :
    (A.filter fun p => gy (qlCub q v) p ≠ 0 ∧ tslope (qlCub q v) p = v.1).card ≤ 2 := by
  set b1 := 2 * q 3 + v.1 * q 4
  set b2 := q 4 + 2 * v.1 * q 5
  have key : ∀ p ∈ A, gy (qlCub q v) p ≠ 0 → tslope (qlCub q v) p = v.1 →
      (q 1 + v.1 * q 2) + b1 * p.1 + b2 * p.2 = 0 := by
    intro p hp hgy hm
    have h1 := tangent_of_gy hgy
    rw [hm, gx_qlCub, gy_qlCub, hq p hp] at h1
    have : lnf v p * ((q 1 + v.1 * q 2) + b1 * p.1 + b2 * p.2) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (hAv p hp)
  by_cases hb : b1 ≠ 0 ∨ b2 ≠ 0
  · exact card_lin_le_two hG hA hb (Finset.filter_subset _ _) fun s hs =>
      key s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2
  push Not at hb
  obtain ⟨hb1, hb2⟩ := hb
  rcases (A.filter fun p => gy (qlCub q v) p ≠ 0 ∧ tslope (qlCub q v) p = v.1).eq_empty_or_nonempty
    with h | ⟨p, hp⟩
  · rw [h]; simp
  exfalso
  obtain ⟨hpA, hgy, hm⟩ := Finset.mem_filter.1 hp
  have hk := key p hpA hgy hm
  rw [hb1, hb2] at hk
  have hline : ∀ t : ℝ, quad q (t, v.1 * t + (p.2 - v.1 * p.1)) = 0 := by
    intro t
    have hqp := hq p hpA
    have : quad q (t, v.1 * t + (p.2 - v.1 * p.1)) = quad q p +
        (t - p.1) * ((q 1 + v.1 * q 2) + b1 * p.1 + b2 * p.2) +
        (t - p.1) ^ 2 * ((b1 + v.1 * b2) / 2) := by
      simp only [quad, b1, b2]; ring
    rw [this, hqp, hb1, hb2]
    have hk0 : q 1 + v.1 * q 2 = 0 := by simpa using hk
    rw [hk0]; ring
  have := card_le_of_line_in_conic hG hA hq0 hq (w := (v.1, p.2 - v.1 * p.1)) hline
  omega

/-- The second point of the tangent at a nice point of the conic is off the conic. -/
private theorem xpt_off_conic {q : Fin 6 → ℝ} {v p : Pt} (hN : Nice (qlCub q v) p)
    (hqp : quad q p = 0) :
    quad q (xpt (qlCub q v) p) ≠ 0 := by
  set m := tslope (qlCub q v) p
  set σ := tpar (qlCub q v) p
  have hlp : lnf v p ≠ 0 := by
    intro h
    have := hN.2.1
    rw [gy_qlCub, hqp, h, mul_zero, add_zero] at this
    exact this rfl
  have hL : (q 1 + 2 * q 3 * p.1 + q 4 * p.2) + m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2) = 0 := by
    have := hN.tangent
    rw [gx_qlCub, gy_qlCub, hqp] at this
    have : lnf v p * ((q 1 + 2 * q 3 * p.1 + q 4 * p.2) +
        m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2)) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left hlp
  have hQ : q 3 + q 4 * m + q 5 * m ^ 2 ≠ 0 := by
    intro h
    have := hN.2.2.1
    rw [s2_qlCub, h, hL] at this
    simp at this
  have e : quad q (xpt (qlCub q v) p) = quad q p +
      σ * ((q 1 + 2 * q 3 * p.1 + q 4 * p.2) + m * (q 2 + q 4 * p.1 + 2 * q 5 * p.2)) +
      σ ^ 2 * (q 3 + q 4 * m + q 5 * m ^ 2) := by
    simp only [xpt, quad]; ring
  rw [e, hqp, hL]
  simp only [zero_add, mul_zero]
  exact mul_ne_zero (pow_ne_zero 2 hN.tpar_ne) hQ

private theorem xpt_on_v {q : Fin 6 → ℝ} {v p : Pt} (hN : Nice (qlCub q v) p) (hqp : quad q p = 0) :
    lnf v (xpt (qlCub q v) p) = 0 := by
  have h := hN.xpt_on
  rw [cub_qlCub] at h
  exact (mul_eq_zero.1 h).resolve_left (xpt_off_conic hN hqp)

/-- A line through a point `s` of a large conic set and two further points of the cubic made of
the conic and the line `v` is not the tangent at `s`. -/
private theorem secant_not_tangent {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hq0 : q ≠ 0) (hq : ∀ a ∈ A, quad q a = 0) (hcard : 6 ≤ A.card) {v s x y : Pt}
    (hs : s ∈ A) (hls : lnf v s ≠ 0) (hgy : gy (qlCub q v) s ≠ 0) {w : Pt}
    (hws : ht s w.1 = w.2) (hwx : ht x w.1 = w.2) (hwy : ht y w.1 = w.2)
    (hxs : x.1 ≠ s.1) (hys : y.1 ≠ s.1) (hxy : x.1 ≠ y.1)
    (fx : cub (qlCub q v) x = 0) (fy : cub (qlCub q v) y = 0) : w.1 ≠ tslope (qlCub q v) s := by
  intro hw
  set c := qlCub q v
  set μ := tslope c s
  have hqs := hq s hs
  have h0 : cub c s = 0 := by rw [cub_qlCub, hqs, zero_mul]
  have ha0 := tangent_of_gy hgy
  have on : ∀ z, ht z w.1 = w.2 → z = (s.1 + (z.1 - s.1), s.2 + (z.1 - s.1) * μ) := by
    intro z hz
    unfold ht at hz hws
    rw [hw] at hz hws
    ext
    · simp
    · simp only; linarith
  have e1 : ∀ z, ht z w.1 = w.2 → cub c z = 0 → z.1 ≠ s.1 →
      s2 c s μ + (z.1 - s.1) * s3 c μ = 0 := by
    intro z hz hcz hzs
    have := cub_line c s μ (z.1 - s.1)
    rw [← on z hz, hcz, h0, ha0] at this
    have : (z.1 - s.1) ^ 2 * (s2 c s μ + (z.1 - s.1) * s3 c μ) = 0 := by
      linear_combination -this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (sub_ne_zero.2 hzs))
  have k1 := e1 x hwx fx hxs
  have k2 := e1 y hwy fy hys
  have hs3 : s3 c μ = 0 := by
    have : (x.1 - y.1) * s3 c μ = 0 := by linear_combination k1 - k2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
  have hs2 : s2 c s μ = 0 := by rw [hs3] at k1; linarith
  have hL : (q 1 + 2 * q 3 * s.1 + q 4 * s.2) + μ * (q 2 + q 4 * s.1 + 2 * q 5 * s.2) = 0 := by
    rw [gx_qlCub, gy_qlCub, hqs] at ha0
    have : lnf v s * ((q 1 + 2 * q 3 * s.1 + q 4 * s.2) +
        μ * (q 2 + q 4 * s.1 + 2 * q 5 * s.2)) = 0 := by linear_combination ha0
    exact (mul_eq_zero.1 this).resolve_left hls
  have hQ : q 3 + q 4 * μ + q 5 * μ ^ 2 = 0 := by
    rw [s2_qlCub, hL, zero_mul, add_zero] at hs2
    exact (mul_eq_zero.1 hs2).resolve_right hls
  have hline : ∀ t : ℝ, quad q (t, μ * t + (s.2 - μ * s.1)) = 0 := by
    intro t
    have : quad q (t, μ * t + (s.2 - μ * s.1)) = quad q s +
        (t - s.1) * ((q 1 + 2 * q 3 * s.1 + q 4 * s.2) + μ * (q 2 + q 4 * s.1 + 2 * q 5 * s.2)) +
        (t - s.1) ^ 2 * (q 3 + q 4 * μ + q 5 * μ ^ 2) := by
      simp only [quad]; ring
    rw [this, hqs, hL, hQ]; ring
  have := card_le_of_line_in_conic hG hA hq0 hq (w := (μ, s.2 - μ * s.1)) hline
  omega

/-!
## Many ordinary chords through a second tangent point off the set
-/

open Classical in
/-- Points of the line `v` whose line to `a` is not a three-point line with a second point of
`A`. -/
private noncomputable def badA (P A : Finset Pt) (v a : Pt) : ℕ :=
  ((ptsOn P v).filter fun d => ¬ ∃ a', a' ∈ A ∧ Tri P a d a').card

open Classical in
/-- Points of `A` whose line to `d` is not a three-point line with a second point of `A`. -/
private noncomputable def badD (P A : Finset Pt) (d : Pt) : ℕ :=
  (A.filter fun a => ¬ ∃ a', a' ∈ A ∧ Tri P d a a').card

/-- The points off a conic set and a line. -/
private noncomputable def offAv (P A : Finset Pt) (v : Pt) : Finset Pt := by
  classical exact P.filter fun x => x ∉ A ∧ ¬ ht x v.1 = v.2

private theorem mem_offAv {P A : Finset Pt} {v x : Pt} :
    x ∈ offAv P A v ↔ x ∈ P ∧ x ∉ A ∧ ¬ ht x v.1 = v.2 := by
  classical simp [offAv]

open Classical in
/-- If the second point `X` of the tangent at a nice point `p` of a conic set is off the set, many
ordinary chords pass through `X`. -/
private theorem card_chords_through {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA2 : ∀ w, (ptsOn A w).card ≤ 2) {q : Fin 6 → ℝ} (hq0 : q ≠ 0)
    (hqA : ∀ a ∈ A, quad q a = 0) (hcard : 6 ≤ A.card) {v : Pt}
    (hAv : ∀ a ∈ A, lnf v a ≠ 0) {p q0 q0' : Pt} (hN : Nice (qlCub q v) p) (hpA : p ∈ A)
    (hX : xpt (qlCub q v) p ∉ P) (hq0A : q0 ∈ A) (hq0'v : ht q0' v.1 = v.2)
    (T1 : Tri P p q0 q0') :
    (ptsOn P v).card ≤ 2 * ((ordl P).filter fun w => ht (xpt (qlCub q v) p) w.1 = w.2).card +
      badA P A v p + badA P A v q0 + badD P A q0' + 5 + 2 * (offAv P A v).card := by
  set c := qlCub q v
  set X := xpt c p
  set D := ptsOn P v
  set E := offAv P A v
  set L := (ordl P).filter fun w => ht X w.1 = w.2
  have hGA : Gen A := hP.subset hAP
  have fA : ∀ a ∈ A, cub c a = 0 := fun a ha => by rw [cub_qlCub, hqA a ha, zero_mul]
  have fD : ∀ d, ht d v.1 = v.2 → cub c d = 0 := fun d hd => by
    rw [cub_qlCub, lnf_eq_zero.2 hd, mul_zero]
  have hXv : ht X v.1 = v.2 := lnf_eq_zero.1 (xpt_on_v hN (hqA p hpA))
  have hXq : quad q X ≠ 0 := xpt_off_conic hN (hqA p hpA)
  have hAv' : ∀ a ∈ A, ¬ ht a v.1 = v.2 := fun a ha h => hAv a ha (lnf_eq_zero.2 h)
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have hDA : ∀ d ∈ D, ∀ a ∈ A, d ≠ a := fun d hd a ha e => hAv' a ha (e ▸ (hmD d hd).2)
  set B1 := D.filter fun d => ¬ ∃ a', a' ∈ A ∧ Tri P p d a'
  set B2 := D.filter fun d => ¬ ∃ a', a' ∈ A ∧ Tri P q0 d a'
  set B3 := D.filter fun d => ∃ a', a' ∈ A ∧ Tri P p d a' ∧ ¬ ∃ s', s' ∈ A ∧ Tri P q0' a' s'
  set Dg := D.filter fun d => d ≠ q0' ∧ ∃ a' s, a' ∈ A ∧ s ∈ A ∧ Tri P p d a' ∧ Tri P q0 d s ∧
    Tri P q0' a' s
  set Ok := D.filter fun d => ∃ a' s s', a' ∈ A ∧ s ∈ A ∧ s' ∈ A ∧ Tri P p d a' ∧
    Tri P q0 d s ∧ Tri P q0' a' s' ∧ s ≠ s' ∧ d ≠ q0' ∧ ∀ e ∈ E, ¬ ht e (ln s s').1 = (ln s s').2
  set Sp : Pt → Finset Pt := fun e => D.filter fun d => ∃ a' s s', a' ∈ A ∧ s ∈ A ∧ s' ∈ A ∧
    Tri P p d a' ∧ Tri P q0 d s ∧ Tri P q0' a' s' ∧ s ≠ s' ∧ d ≠ q0' ∧
      ht e (ln s s').1 = (ln s s').2
  have hcover : D ⊆ B1 ∪ B2 ∪ B3 ∪ {q0'} ∪ Dg ∪ Ok ∪ E.biUnion Sp := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    by_cases h1 : ∃ a', a' ∈ A ∧ Tri P p d a'
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.2 ⟨hd, h1⟩))))))
    by_cases h2 : ∃ a', a' ∈ A ∧ Tri P q0 d a'
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hd, h2⟩))))))
    obtain ⟨a', ha', T2⟩ := h1
    obtain ⟨s, hs, T3⟩ := h2
    by_cases h3 : ∃ s', s' ∈ A ∧ Tri P q0' a' s'
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.2
        ⟨hd, a', ha', T2, h3⟩)))))
    obtain ⟨s', hs', T4⟩ := h3
    by_cases hdq : d = q0'
    · exact Or.inl (Or.inl (Or.inl (Or.inr hdq)))
    by_cases hss : s = s'
    · subst hss
      exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.2 ⟨hd, hdq, a', s, ha', hs, T2, T3, T4⟩)))
    by_cases hE : ∃ e ∈ E, ht e (ln s s').1 = (ln s s').2
    · obtain ⟨e, he, hel⟩ := hE
      exact Or.inr ⟨e, he, Finset.mem_filter.2 ⟨hd, a', s, s', ha', hs, hs', T2, T3, T4, hss,
        hdq, hel⟩⟩
    · push Not at hE
      exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hd, a', s, s', ha', hs, hs', T2, T3, T4, hss,
        hdq, hE⟩))
  have hB1 : B1.card = badA P A v p := rfl
  have hB2 : B2.card = badA P A v q0 := rfl
  have hB3 : B3.card ≤ badD P A q0' := by
    refine card_le_of_rel (fun d a' => Tri P p d a') ?_ ?_
    · intro d hd
      obtain ⟨-, a', ha', T2, h3⟩ := Finset.mem_filter.1 hd
      exact ⟨a', Finset.mem_filter.2 ⟨ha', h3⟩, T2⟩
    · intro d _ d' _ a' h1 h2
      exact Tri.unique hP h1 h2
  have hDg : Dg.card ≤ 4 := by
    have hsub : Dg.card ≤ ((A.filter fun s => q 2 + q 4 * s.1 + 2 * q 5 * s.2 = 0) ∪
        (A.filter fun s => gy c s ≠ 0 ∧ ht X (tline c s).1 = (tline c s).2)).card := by
      refine card_le_of_rel (fun d s => Tri P q0 d s) ?_ ?_
      · intro d hd
        obtain ⟨hdD, hdq, a', s, ha', hs, T2, T3, T4⟩ := Finset.mem_filter.1 hd
        refine ⟨s, ?_, T3⟩
        by_cases hgy : gy c s = 0
        · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, ?_⟩)
          rw [gy_qlCub, hqA s hs, add_zero] at hgy
          exact (mul_eq_zero.1 hgy).resolve_right (hAv s hs)
        · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, hgy, ?_⟩)
          have hcfg : Cfg P p q0 q0' d a' s s :=
            ⟨T1, T2, T3, T4, hDA d hdD q0 hq0A, hdq,
              (hDA q0' (mem_ptsOn.2 ⟨T1.2.2.1, hq0'v⟩) a' ha').symm⟩
          have hC1 : (ln q0 d).1 ≠ tslope c s :=
            secant_not_tangent hGA hA2 hq0 hqA hcard hs (hAv s hs) hgy T3.2.2.2.2.2.2.1
              (ht_ln_left _ _) (T3.on_mid hP) (hP.ne T3.1 T3.2.2.1 T3.2.2.2.2.1.symm)
              (hP.ne T3.2.1 T3.2.2.1 T3.2.2.2.2.2.1)
              (hP.ne T3.1 T3.2.1 T3.2.2.2.1.symm) (fA q0 hq0A) (fD d (hmD d hdD).2)
          exact xpt_on_tangent' hP hN hgy hcfg rfl hC1 (fA q0 hq0A) (fD q0' hq0'v)
            (fD d (hmD d hdD).2) (fA a' ha') (fA s hs)
      · intro d _ d' _ s h1 h2
        exact Tri.unique hP h1 h2
    have h1 := card_vert_conic hGA hA2 hq0 hqA (by omega)
    have h2 := card_conic_polar hGA hA2 hqA hXq (Finset.filter_subset _ _) (S :=
      A.filter fun s => gy c s ≠ 0 ∧ ht X (tline c s).1 = (tline c s).2) fun s hs =>
        ⟨(Finset.mem_filter.1 hs).2.1, hAv s (Finset.mem_filter.1 hs).1,
          (Finset.mem_filter.1 hs).2.2⟩
    have h3 := Finset.card_union_le (A.filter fun s => q 2 + q 4 * s.1 + 2 * q 5 * s.2 = 0)
      (A.filter fun s => gy c s ≠ 0 ∧ ht X (tline c s).1 = (tline c s).2)
    omega
  -- the chord through `X` of a configuration with `s ≠ s'`
  have chord : ∀ d ∈ D, ∀ a' s s', a' ∈ A → s ∈ A → s' ∈ A → Tri P p d a' → Tri P q0 d s →
      Tri P q0' a' s' → s ≠ s' → d ≠ q0' → ht X (ln s s').1 = (ln s s').2 := by
    intro d hd a' s s' ha' hs hs' T2 T3 T4 hss hdq
    have hcfg : Cfg P p q0 q0' d a' s s' :=
      ⟨T1, T2, T3, T4, hDA d hd q0 hq0A, hdq,
        (hDA q0' (mem_ptsOn.2 ⟨T1.2.2.1, hq0'v⟩) a' ha').symm⟩
    exact xpt_on_line hP hN hcfg hss (fA q0 hq0A) (fD q0' hq0'v) (fD d (hmD d hd).2)
      (fA a' ha') (fA s hs) (fA s' hs')
  have hOk : Ok.card ≤ 2 * L.card := by
    have h1 : Ok.card ≤ (L.sigma fun w => ptsOn P w).card := by
      refine card_le_of_rel (fun d i => Tri P q0 d i.2 ∧ ∃ s', i.1 = ln i.2 s') ?_ ?_
      · intro d hd
        obtain ⟨hdD, a', s, s', ha', hs, hs', T2, T3, T4, hss, hdq, hE⟩ := Finset.mem_filter.1 hd
        have hon := chord d hdD a' s s' ha' hs hs' T2 T3 T4 hss hdq
        have hsP := hAP hs
        have hs'P := hAP hs'
        have hxs := hP.ne hsP hs'P hss
        have hpts : ptsOn P (ln s s') = {s, s'} := by
          ext z
          simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hzl⟩
            by_contra hne
            push Not at hne
            by_cases hzA : z ∈ A
            · have hsub : ({s, s', z} : Finset Pt) ⊆ ptsOn A (ln s s') := by
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl | rfl
                exacts [mem_ptsOn.2 ⟨hs, ht_ln_left _ _⟩, mem_ptsOn.2 ⟨hs', ht_ln_right hxs⟩,
                  mem_ptsOn.2 ⟨hzA, hzl⟩]
              have := Finset.card_le_card hsub
              rw [Finset.card_eq_three.2 ⟨s, s', z, hss, hne.1.symm, hne.2.symm, rfl⟩] at this
              have := hA2 (ln s s')
              omega
            by_cases hzv : ht z v.1 = v.2
            · have hXz : X ≠ z := fun e => hX (e ▸ hz)
              by_cases hx1 : X.1 = z.1
              · exact hXz (eq_of_line hon hzl hx1)
              · have e1 := eq_ln hx1 hXv hzv
                have e2 := eq_ln hx1 hon hzl
                exact hAv' s hs (by rw [e1, ← e2]; exact ht_ln_left s s')
            · exact hE z (mem_offAv.2 ⟨hz, hzA, hzv⟩) hzl
          · rintro (rfl | rfl)
            exacts [⟨hsP, ht_ln_left _ _⟩, ⟨hs'P, ht_ln_right hxs⟩]
        refine ⟨⟨ln s s', s⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_ordl.2
          ⟨ln_mem_verts hP hsP hs'P hss, by rw [hpts]; exact Finset.card_pair hss⟩, hon⟩,
          mem_ptsOn.2 ⟨hsP, ht_ln_left _ _⟩⟩, T3, s', rfl⟩
      · rintro d - d' - ⟨w, x⟩ ⟨h1, -⟩ ⟨h2, -⟩
        exact Tri.unique hP h1 h2
    have h2 : (L.sigma fun w => ptsOn P w).card = 2 * L.card := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun w hw =>
        (mem_ordl.1 (Finset.mem_filter.1 hw).1).2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hSp : ∀ e ∈ E, (Sp e).card ≤ 2 := by
    intro e he
    obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
    have hXe : X ≠ e := fun h => hX (h ▸ heP)
    by_cases hx1 : X.1 = e.1
    · have : Sp e = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
        obtain ⟨hdD, a', s, s', ha', hs, hs', T2, T3, T4, hss, hdq, hel⟩ := Finset.mem_filter.1 hd
        exact hXe (eq_of_line (chord d hdD a' s s' ha' hs hs' T2 T3 T4 hss hdq) hel hx1)
      rw [this]; simp
    refine le_trans ?_ (hA2 (ln X e))
    refine card_le_of_rel (fun d x => Tri P q0 d x) ?_ ?_
    · intro d hd
      obtain ⟨hdD, a', s, s', ha', hs, hs', T2, T3, T4, hss, hdq, hel⟩ := Finset.mem_filter.1 hd
      have e1 : ln s s' = ln X e := eq_ln hx1 (chord d hdD a' s s' ha' hs hs' T2 T3 T4 hss hdq) hel
      refine ⟨s, mem_ptsOn.2 ⟨hs, ?_⟩, T3⟩
      rw [← e1]; exact ht_ln_left _ _
    · intro d _ d' _ x h1 h2
      exact Tri.unique hP h1 h2
  have h3 : (E.biUnion Sp).card ≤ 2 * E.card := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hSp
  have h4 := Finset.card_le_card hcover
  have u1 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ {q0'} ∪ Dg ∪ Ok) (E.biUnion Sp)
  have u2 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ {q0'} ∪ Dg) Ok
  have u3 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ {q0'}) Dg
  have u4 := Finset.card_union_le (B1 ∪ B2 ∪ B3) {q0'}
  have u5 := Finset.card_union_le (B1 ∪ B2) B3
  have u6 := Finset.card_union_le B1 B2
  simp only [Finset.card_singleton] at u4
  omega

/-!
## Counting fractional linear maps on an ordered set

A fractional linear map is monotone on each side of its pole. Split each axis into blocks of
64 consecutive ranks. A monotone graph meets at most twice the number of blocks in the resulting
grid, so a graph covering half the inputs contains many triples in single cells. Three matches
determine the map.
-/

/-- Coefficients of a fractional linear map `x ↦ (a x + b) / (c x + d)`. -/
private structure FracMap where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace FracMap

/-- Determinant of the coefficient matrix. -/
private def det (f : FracMap) : ℝ := f.a * f.d - f.b * f.c

/-- A match between an input and a finite output. -/
private def Maps (f : FracMap) (x y : ℝ) : Prop :=
  f.c * x + f.d ≠ 0 ∧ (f.c * x + f.d) * y = f.a * x + f.b

/-- Two coefficient matrices agree up to a scalar. -/
private def Scales (f g : FracMap) : Prop :=
  ∃ r : ℝ, f.a = r * g.a ∧ f.b = r * g.b ∧ f.c = r * g.c ∧ f.d = r * g.d

private theorem common {f g : FracMap} {x y : ℝ} (h : f.Maps x y) (k : g.Maps x y) :
    f.b * g.d - f.d * g.b + (f.a * g.d + f.b * g.c - f.c * g.b - f.d * g.a) * x +
      (f.a * g.c - f.c * g.a) * x ^ 2 = 0 := by
  linear_combination (f.c * x + f.d) * k.2 - (g.c * x + g.d) * h.2

private theorem scales_of_three {f g : FracMap} (hg : g.det ≠ 0) {x y z u v w : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : f.Maps x u) (h2 : f.Maps y v)
    (h3 : f.Maps z w) (k1 : g.Maps x u) (k2 : g.Maps y v) (k3 : g.Maps z w) : f.Scales g := by
  obtain ⟨p, q, r⟩ := poly2_zero hxy hxz hyz (common h1 k1) (common h2 k2) (common h3 k3)
  refine ⟨(f.a * g.d - f.c * g.b) / g.det, ?_, ?_, ?_, ?_⟩ <;>
    field_simp <;> unfold det
  · linear_combination -g.b * r
  · linear_combination g.a * p - g.b * q
  · linear_combination -g.d * r
  · linear_combination g.c * p - g.d * q

private theorem diff {f : FracMap} {x y u v : ℝ} (a : f.Maps x u) (b : f.Maps y v) :
    (f.c * x + f.d) * (f.c * y + f.d) * (v - u) = f.det * (y - x) := by
  unfold det
  linear_combination (f.c * x + f.d) * b.2 - (f.c * y + f.d) * a.2

private noncomputable def rank (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (· < x)).card

private theorem rank_lt {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (h : x < y) :
    rank S x < rank S y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)
  · intro z hz
    obtain ⟨hz, he⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hz, he.trans h⟩
  · exact Finset.mem_filter.2 ⟨hx, h⟩
  · simp

private theorem rank_inj {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : rank S x = rank S y) : x = y := by
  rcases lt_trichotomy x y with e | e | e
  · exact absurd h (rank_lt hx e).ne
  · exact e
  · exact absurd h (rank_lt hy e).ne'

private theorem rank_le (S : Finset ℝ) (x : ℝ) : rank S x ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private noncomputable def cell (S : Finset ℝ) (p : ℝ × ℝ) : ℕ × ℕ :=
  (rank S p.1 / 64, rank S p.2 / 64)

private noncomputable def code (S : Finset ℝ) (p : ℝ × ℝ) : ℕ × ℕ :=
  (rank S p.1 % 64, rank S p.2 % 64)

private theorem decode {S : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ S ×ˢ S) (hq : q ∈ S ×ˢ S)
    (hc : cell S p = cell S q) (hd : code S p = code S q) : p = q := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 hq
  simp only [cell, code, Prod.mk.injEq] at hc hd
  exact Prod.ext (rank_inj h1 h3 (by omega)) (rank_inj h2 h4 (by omega))

private theorem cell_count {H : Finset (ℝ × ℝ)} {X : Finset ℝ}
    (hH : H ⊆ X ×ˢ X) (f : FracMap) (hm : ∀ p ∈ H, f.Maps p.1 p.2)
    (hs : ∀ p ∈ H, ∀ q ∈ H, 0 < (f.c * p.1 + f.d) * (f.c * q.1 + f.d)) :
    (H.image (cell X)).card ≤ 2 * (X.card / 64) + 1 := by
  classical
  let idx := fun t : ℕ × ℕ => t.1 + (if 0 < f.det then t.2 else X.card / 64 - t.2)
  have hle : ∀ p ∈ H, (cell X p).1 ≤ X.card / 64 ∧ (cell X p).2 ≤ X.card / 64 :=
    fun p _ => ⟨Nat.div_le_div_right (rank_le X p.1), Nat.div_le_div_right (rank_le X p.2)⟩
  have he : ∀ p ∈ H, ∀ q ∈ H, p.1 ≤ q.1 → idx (cell X p) = idx (cell X q) →
      cell X p = cell X q := by
    intro p hp q hq h e
    have d := diff (hm p hp) (hm q hq)
    have s := hs p hp q hq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 (hH hp)
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 (hH hq)
    have mono : ∀ a ∈ X, ∀ b : ℝ, a ≤ b → rank X a / 64 ≤ rank X b / 64 := by
      intro a ha b hab
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact Nat.div_le_div_right (rank_lt ha hlt).le
    have h1 : (cell X p).1 ≤ (cell X q).1 := mono _ hp1 _ h
    have h2 := (hle p hp).2
    have h3 := (hle q hq).2
    unfold idx at e
    split at e
    · have hy : p.2 ≤ q.2 := sub_nonneg.1 (nonneg_of_mul_nonneg_right
        (d.symm ▸ mul_nonneg (le_of_lt ‹0 < f.det›) (sub_nonneg.2 h)) s)
      have h4 : (cell X p).2 ≤ (cell X q).2 := mono _ hp2 _ hy
      exact Prod.ext (by omega) (by omega)
    · have hneg : f.det ≤ 0 := le_of_not_gt ‹_›
      have hy : q.2 ≤ p.2 := sub_nonpos.1 (nonpos_of_mul_nonpos_right
        (d.symm ▸ mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.2 h)) s)
      have h4 : (cell X q).2 ≤ (cell X p).2 := mono _ hq2 _ hy
      exact Prod.ext (by omega) (by omega)
  have : (H.image (cell X)).card ≤ (Finset.range (2 * (X.card / 64) + 1)).card := by
    refine Finset.card_le_card_of_injOn idx ?_ ?_
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
      have := hle p hp
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by unfold idx; split <;> omega))
    · intro u hu v hv h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      rcases le_total p.1 q.1 with h' | h'
      · exact he p hp q hq h' h
      · exact (he q hq p hp h' h.symm).symm
  rwa [Finset.card_range] at this

open Classical in
private noncomputable def graph (S : Finset ℝ) (f : FracMap) : Finset (ℝ × ℝ) :=
  (S ×ˢ S).filter fun p => f.Maps p.1 p.2

open Classical in
private noncomputable def rich (S : Finset ℝ) (f : FracMap) : Finset (ℝ × ℝ) :=
  (graph S f).filter fun p => 2 < ((graph S f).filter fun q => cell S q = cell S p).card

private theorem rich_size {S : Finset ℝ} (hn : 64 ≤ S.card) (f : FracMap)
    (hs : S.card ≤ 2 * (graph S f).card) : S.card ≤ 8 * (rich S f).card := by
  classical
  let G := graph S f
  let pos := fun p : ℝ × ℝ => 0 < f.c * p.1 + f.d
  have hm : ∀ p ∈ G, f.Maps p.1 p.2 := fun p h => (Finset.mem_filter.1 h).2
  obtain ⟨H, hH, hc, hp⟩ : ∃ H ⊆ G, G.card ≤ 2 * H.card ∧
      ∀ p ∈ H, ∀ q ∈ H, 0 < (f.c * p.1 + f.d) * (f.c * q.1 + f.d) := by
    have := Finset.card_filter_add_card_filter_not (s := G) pos
    by_cases h : G.card ≤ 2 * (G.filter pos).card
    · exact ⟨_, Finset.filter_subset _ _, h, fun p hp q hq =>
        mul_pos (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2⟩
    · have hneg : ∀ p ∈ G.filter (fun x => ¬ pos x), f.c * p.1 + f.d < 0 := by
        intro p hp
        obtain ⟨hp, hnp⟩ := Finset.mem_filter.1 hp
        exact lt_of_le_of_ne (not_lt.1 hnp) (hm p hp).1
      exact ⟨G.filter fun x => ¬ pos x, Finset.filter_subset _ _, by omega,
        fun p hp q hq => mul_pos_of_neg_of_neg (hneg p hp) (hneg q hq)⟩
  have hcells := cell_count (hH.trans (Finset.filter_subset _ _)) f
    (fun p h => hm p (hH h)) hp
  let B := H \ rich S f
  have hb : B.card ≤ 2 * (H.image (cell S)).card := by
    have h : ∀ p ∈ B, cell S p ∈ H.image (cell S) := fun p h =>
      Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 h).1
    apply Finset.card_le_mul_card_image_of_maps_to h 2
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
    rcases (B.filter fun q => cell S q = cell S p).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · rw [he]; simp
    obtain ⟨hq, eq⟩ := Finset.mem_filter.1 hq
    have hnq := (Finset.mem_sdiff.1 hq).2
    refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _
      (show B ⊆ graph S f from (Finset.sdiff_subset.trans hH)))) (le_of_not_gt fun hc => ?_)
    exact hnq (Finset.mem_filter.2 ⟨hH (Finset.mem_sdiff.1 hq).1, by rw [eq]; exact hc⟩)
  have : H.card ≤ B.card + (rich S f).card := Finset.card_le_card_sdiff_add_card
  change S.card ≤ 2 * G.card at hs
  omega

private theorem input_ne {f : FracMap} {p q : ℝ × ℝ} (h : f.Maps p.1 p.2)
    (k : f.Maps q.1 q.2) (hne : p ≠ q) : p.1 ≠ q.1 := by
  intro e
  apply hne
  refine Prod.ext e (mul_left_cancel₀ h.1 ?_)
  rw [h.2, e, k.2]

private noncomputable def Witness (S : Finset ℝ) (f : FracMap) (p : ℝ × ℝ) (m n : ℕ × ℕ) : Prop :=
  ∃ q ∈ graph S f, ∃ r ∈ graph S f, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ cell S q = cell S p ∧
    cell S r = cell S p ∧ code S q = m ∧ code S r = n

private theorem witness_exists {S : Finset ℝ} {f : FracMap} {p : ℝ × ℝ}
    (hp : p ∈ rich S f) : ∃ m n, Witness S f p m n := by
  classical
  let L := (graph S f).filter fun q => cell S q = cell S p
  obtain ⟨hp, h⟩ := Finset.mem_filter.1 hp
  have hc := Finset.card_erase_add_one (show p ∈ L from Finset.mem_filter.2 ⟨hp, rfl⟩)
  change 2 < L.card at h
  obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.1 (show 1 < (L.erase p).card by omega)
  obtain ⟨hqp, hq⟩ := Finset.mem_erase.1 hq
  obtain ⟨hrp, hr⟩ := Finset.mem_erase.1 hr
  obtain ⟨hq, eq⟩ := Finset.mem_filter.1 hq
  obtain ⟨hr, er⟩ := Finset.mem_filter.1 hr
  exact ⟨_, _, q, hq, r, hr, hqp.symm, hrp.symm, hqr, eq, er, rfl, rfl⟩

private theorem witness_scales {S : Finset ℝ} {f g : FracMap} {p : ℝ × ℝ} {m n : ℕ × ℕ}
    (hg : g.det ≠ 0) (hp : p ∈ rich S f) (hp' : p ∈ rich S g)
    (h : Witness S f p m n) (k : Witness S g p m n) : f.Scales g := by
  classical
  obtain ⟨q, hq, r, hr, hpq, hpr, hqr, eq, er, em, en⟩ := h
  obtain ⟨q', hq', r', hr', -, -, -, eq', er', em', en'⟩ := k
  have e1 := decode (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq').1
    (eq.trans eq'.symm) (em.trans em'.symm)
  have e2 := decode (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr').1
    (er.trans er'.symm) (en.trans en'.symm)
  subst q' r'
  have a := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
  have b := (Finset.mem_filter.1 hq).2
  have c := (Finset.mem_filter.1 hr).2
  exact scales_of_three hg (input_ne a b hpq) (input_ne a c hpr) (input_ne b c hqr)
    a b c (Finset.mem_filter.1 (Finset.mem_filter.1 hp').1).2 (Finset.mem_filter.1 hq').2
    (Finset.mem_filter.1 hr').2

open Classical in
/-- A family of projectively distinct invertible fractional linear maps taking at least half
of a finite set of at least 64 reals back into the set has size at most `8 * 64 ^ 4` times its
cardinality. -/
private theorem family_bound {ι : Type*} (I : Finset ι) (S : Finset ℝ) (hn : 64 ≤ S.card)
    (f : ι → FracMap) (hd : ∀ i ∈ I, (f i).det ≠ 0)
    (hu : ∀ i ∈ I, ∀ j ∈ I, (f i).Scales (f j) → i = j)
    (hs : ∀ i ∈ I, S.card ≤ 2 * (S.filter fun x => ∃ y ∈ S, (f i).Maps x y).card) :
    I.card ≤ 134217728 * S.card := by
  let R := I.sigma fun i => rich S (f i)
  obtain ⟨C, hC⟩ : ∃ C : Finset (ℕ × ℕ), C = Finset.range 64 ×ˢ Finset.range 64 := ⟨_, rfl⟩
  have hcode : ∀ p, code S p ∈ C := by
    intro p
    simp only [code, hC, Finset.mem_product, Finset.mem_range]
    omega
  have hb : R.card ≤ ((S ×ˢ S) ×ˢ (C ×ˢ C)).card := by
    refine card_le_of_rel (fun i j => i.2 = j.1 ∧ Witness S (f i.1) i.2 j.2.1 j.2.2) ?_ ?_
    · rintro ⟨i, p⟩ hip
      obtain ⟨hi, hp⟩ := Finset.mem_sigma.1 hip
      obtain ⟨m, n, hw⟩ := witness_exists hp
      have hc : m ∈ C ∧ n ∈ C := by
        obtain ⟨q, -, r, -, -, -, -, -, -, rfl, rfl⟩ := hw
        exact ⟨hcode q, hcode r⟩
      exact ⟨(p, m, n), Finset.mem_product.2 ⟨(Finset.mem_filter.1
        (Finset.mem_filter.1 hp).1).1, Finset.mem_product.2 hc⟩, rfl, hw⟩
    · rintro ⟨i, p⟩ hip ⟨j, q⟩ hjq ⟨r, m, n⟩ ⟨e, h⟩ ⟨e', k⟩
      change p = r at e
      change q = r at e'
      subst p q
      obtain ⟨hi, hp⟩ := Finset.mem_sigma.1 hip
      obtain ⟨hj, hq⟩ := Finset.mem_sigma.1 hjq
      have := hu i hi j hj (witness_scales (hd j hj) hp hq h k)
      subst j
      rfl
  have hl : I.card * S.card ≤ 8 * R.card := by
    unfold R
    rw [Finset.card_sigma, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => rich_size hn _ ((hs i hi).trans
      (Nat.mul_le_mul_left 2 ?_))
    refine card_le_of_rel (fun x p => x = p.1) ?_ (fun x _ y _ p h k => h.trans k.symm)
    intro x hx
    obtain ⟨hx, y, hy, hxy⟩ := Finset.mem_filter.1 hx
    exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩
  simp only [hC, Finset.card_product, Finset.card_range] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card by omega)
  exact hl.trans ((Nat.mul_le_mul_left _ hb).trans_eq (by ring))

end FracMap

/-!
## Chord involutions of a conic

Put a conic in homogeneous coordinates `XZ = Y²` with one chosen point at infinity. A chord
through `p` pairs parameters `t,u` according to `X(p) t u - Y(p) (t + u) + Z(p) = 0`.
A product of two such involutions determines the line joining their centres.
-/

/-- Coefficients of a homogeneous coordinate change based at `o`. -/
private structure ChordFrame where
  o : Pt
  l : ℝ
  m : ℝ
  r : ℝ
  b : ℝ
  c : ℝ
  hm : m ≠ 0
  hr : r ≠ 0

namespace FracMap

/-- Composition, with `f` applied first. -/
private def thenMap (f g : FracMap) : FracMap :=
  ⟨g.a * f.a + g.b * f.c, g.a * f.b + g.b * f.d,
    g.c * f.a + g.d * f.c, g.c * f.b + g.d * f.d⟩

private theorem det_thenMap (f g : FracMap) : (f.thenMap g).det = f.det * g.det := by
  simp only [det, thenMap]
  ring

private theorem Maps.thenMap {f g : FracMap} {x y z : ℝ} (h : f.Maps x y) (k : g.Maps y z) :
    (f.thenMap g).Maps x z := by
  have e : (f.thenMap g).c * x + (f.thenMap g).d = (f.c * x + f.d) * (g.c * y + g.d) := by
    simp only [FracMap.thenMap]
    linear_combination -g.c * h.2
  refine ⟨by rw [e]; exact mul_ne_zero h.1 k.1, ?_⟩
  rw [e, mul_assoc, k.2]
  simp only [FracMap.thenMap]
  linear_combination g.a * h.2

private theorem Maps.injective {f : FracMap} (hf : f.det ≠ 0) {x y z : ℝ} (h : f.Maps x z)
    (k : f.Maps y z) : x = y := by
  have e : f.det * (x - y) = 0 := by
    unfold det
    linear_combination (f.c * x + f.d) * k.2 - (f.c * y + f.d) * h.2
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hf)

end FracMap

namespace ChordFrame

variable (F : ChordFrame)

/-- Linear form defining the tangent at the base point. -/
private def tangent (p : Pt) : ℝ := F.l * (p.1 - F.o.1) + F.m * (p.2 - F.o.2)

/-- First homogeneous coordinate. -/
private def X (p : Pt) : ℝ := F.r * F.tangent p

/-- Second homogeneous coordinate. -/
private def Y (p : Pt) : ℝ := F.r * (p.1 - F.o.1)

/-- Third homogeneous coordinate. -/
private def Z (p : Pt) : ℝ := -(F.m ^ 2 + F.b * (p.1 - F.o.1) + F.c * F.tangent p)

/-- The chord map of a centre, in coordinates on the conic. -/
private def chord (p : Pt) : FracMap := ⟨F.Y p, -F.Z p, F.X p, -F.Y p⟩

/-- The parameter on the conic away from `o`. -/
private noncomputable def par (p : Pt) : ℝ := F.Y p / F.X p

/-- The chosen base point belongs to `A`, and `A` is the zero set of the determinant in `P`. -/
private def Fits (P A : Finset Pt) : Prop := F.o ∈ A ∧ ∀ p ∈ P, (F.chord p).det = 0 ↔ p ∈ A

private theorem tangent_condition {q : Fin 6 → ℝ} {o : Pt} (ho : quad q o = 0)
    (hl : F.l = q 1 + 2 * q 3 * o.1 + q 4 * o.2) (hm : F.m = q 2 + q 4 * o.1 + 2 * q 5 * o.2)
    (hr : F.r = q 3 * F.m ^ 2 - q 4 * F.l * F.m + q 5 * F.l ^ 2)
    (hb : F.b = q 4 * F.m - 2 * q 5 * F.l) (hc : F.c = q 5) (he : F.o = o) (p : Pt) :
    (F.chord p).det = -(F.r * F.m ^ 2) * quad q p := by
  have hq : quad q p = F.tangent p + q 3 * (p.1 - o.1) ^ 2 +
      q 4 * ((p.1 - o.1) * (p.2 - o.2)) + q 5 * (p.2 - o.2) ^ 2 := by
    rw [tangent, he, hl, hm]
    unfold quad at *
    linear_combination ho
  rw [hq]
  simp only [FracMap.det, chord, X, Y, Z, tangent, he, hb, hc]
  linear_combination -F.r * (p.1 - o.1)^2 * hr

/-- A frame for a large conic with no collinear triples. -/
private theorem exists_frame {P A : Finset Pt} (hP : Gen P) (hA : ConicSet P A) (hn : 6 ≤ A.card) :
    ∃ F : ChordFrame, F.Fits P A := by
  classical
  obtain ⟨hAP, hA, q, hq0, hq, he⟩ := hA
  have hv := card_vert_conic (hP.subset hAP) hA hq0 hq (by omega)
  obtain ⟨o, ho, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hv.trans_lt (by omega : 2 < A.card))
  let l := q 1 + 2 * q 3 * o.1 + q 4 * o.2
  let m := q 2 + q 4 * o.1 + 2 * q 5 * o.2
  let r := q 3 * m ^ 2 - q 4 * l * m + q 5 * l ^ 2
  have hm : m ≠ 0 := fun h => hm (Finset.mem_filter.2 ⟨ho, h⟩)
  have hr : r ≠ 0 := by
    intro hr
    let v : Pt := (-l / m, o.2 - -l / m * o.1)
    have hall : ∀ t, quad q (t, v.1 * t + v.2) = 0 := by
      intro t
      have e : quad q (t, v.1 * t + v.2) = quad q o +
          (l + m * v.1) * (t - o.1) +
          (q 3 + q 4 * v.1 + q 5 * v.1 ^ 2) * (t - o.1) ^ 2 := by
        simp only [v, quad, l, m]
        ring
      have h1 : l + m * v.1 = 0 := by change l + m * (-l / m) = 0; field_simp; ring
      have h2 : q 3 + q 4 * v.1 + q 5 * v.1 ^ 2 = 0 := by
        change q 3 + q 4 * (-l / m) + q 5 * (-l / m) ^ 2 = 0
        field_simp
        unfold r at hr
        linear_combination hr
      rw [e, hq o ho, h1, h2]; ring
    have := card_le_of_line_in_conic (hP.subset hAP) hA hq0 hq hall
    omega
  let F : ChordFrame := ⟨o, l, m, r, q 4 * m - 2 * q 5 * l, q 5, hm, hr⟩
  refine ⟨F, ho, fun p hp => ?_⟩
  rw [F.tangent_condition (hq o ho) rfl rfl rfl rfl rfl rfl p]
  have hnz := neg_ne_zero.2 (mul_ne_zero F.hr (pow_ne_zero 2 F.hm))
  exact ⟨fun h => he p hp ((mul_eq_zero.1 h).resolve_left hnz),
    fun h => by rw [hq _ h, mul_zero]⟩

variable {F} {P A : Finset Pt}

private theorem par_form (hP : Gen P) (hA : A ⊆ P) (hF : F.Fits P A)
    {p : Pt} (hp : p ∈ A.erase F.o) :
    F.X p ≠ 0 ∧ F.Y p = F.X p * F.par p ∧ F.Z p = F.X p * F.par p ^ 2 := by
  obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
  have hd := (hF.2 p (hA hp)).2 hp
  simp only [chord, FracMap.det] at hd
  have hy : F.Y p ≠ 0 := mul_ne_zero F.hr (sub_ne_zero.2 (hP.ne (hA hp) (hA hF.1) hne))
  have hx : F.X p ≠ 0 := by
    intro hx
    rw [hx] at hd
    exact (pow_ne_zero 2 hy) (by nlinarith)
  refine ⟨hx, (mul_div_cancel₀ _ hx).symm, ?_⟩
  unfold par
  field_simp
  linear_combination hd

private theorem par_inj (hP : Gen P) (hA : A ⊆ P) (hF : F.Fits P A) :
    Set.InjOn F.par (A.erase F.o : Finset Pt) := by
  intro p hp q hq e
  obtain ⟨hp1, hp2, hp3⟩ := par_form hP hA hF (Finset.mem_coe.1 hp)
  obtain ⟨hq1, hq2, hq3⟩ := par_form hP hA hF (Finset.mem_coe.1 hq)
  have ey : F.Y p * F.X q = F.Y q * F.X p := by rw [hp2, hq2, e]; ring
  have ez : F.Z p * F.X q = F.Z q * F.X p := by rw [hp3, hq3, e]; ring
  have ex : F.X p = F.X q := by
    apply sub_eq_zero.1
    apply mul_left_cancel₀ (mul_ne_zero F.hr (pow_ne_zero 2 F.hm))
    rw [mul_zero]
    simp only [X, Y, Z] at ey ez ⊢
    linear_combination F.r * ez + F.b * ey
  rw [ex] at ey
  have h := mul_right_cancel₀ hq1 ey
  exact hP (Finset.mem_coe.2 (hA (Finset.mem_of_mem_erase (Finset.mem_coe.1 hp))))
    (Finset.mem_coe.2 (hA (Finset.mem_of_mem_erase (Finset.mem_coe.1 hq))))
    (sub_left_inj.1 (mul_left_cancel₀ F.hr h))

private theorem maps_of_eq {f : FracMap} {x y : ℝ} (hf : f.det ≠ 0)
    (he : (f.c * x + f.d) * y = f.a * x + f.b) : f.Maps x y := by
  refine ⟨fun h => hf ?_, he⟩
  rw [h, zero_mul] at he
  unfold FracMap.det
  linear_combination f.a * h + f.c * he

private theorem maps_chord (hP : Gen P) (hA : A ⊆ P) (hF : F.Fits P A) {p x y : Pt}
    (hp : p ∈ P) (hpA : p ∉ A) (hx : x ∈ A.erase F.o) (hy : y ∈ A.erase F.o) (hxy : x ≠ y)
    (h : ht y (ln p x).1 = (ln p x).2) : (F.chord p).Maps (F.par x) (F.par y) := by
  let L := fun z => F.X z * (F.par x * F.par y) - F.Y z * (F.par x + F.par y) + F.Z z
  have hL : IsLin L := by
    let a := F.r * (F.par x * F.par y) - F.c
    let b := -(F.r * (F.par x + F.par y) + F.b)
    refine ⟨![-F.m^2 - (a * F.l + b) * F.o.1 - a * F.m * F.o.2, a * F.l + b, a * F.m], ?_⟩
    intro z
    simp only [lin, Matrix.cons_val, L, a, b, X, Y, Z, tangent]
    ring
  obtain ⟨-, hx2, hx3⟩ := par_form hP hA hF hx
  obtain ⟨-, hy2, hy3⟩ := par_form hP hA hF hy
  have hx0 : L x = 0 := by unfold L; rw [hx2, hx3]; ring
  have hy0 : L y = 0 := by unfold L; rw [hy2, hy3]; ring
  have hxP := hA (Finset.mem_of_mem_erase hx)
  have hyP := hA (Finset.mem_of_mem_erase hy)
  have hpx : p ≠ x := fun e => hpA (e ▸ Finset.mem_of_mem_erase hx)
  obtain ⟨k, hk⟩ := hL.of_line (hP.ne hxP hyP hxy) (lnf_ln_right (hP.ne hp hxP hpx))
    (lnf_eq_zero.2 h) hx0 hy0
  have hp0 : L p = 0 := by rw [hk, lnf_ln_left, zero_mul]
  apply maps_of_eq fun he => hpA ((hF.2 p hp).1 he)
  simp only [chord, L] at hp0 ⊢
  linear_combination hp0

variable (F)

/-- Product of the chord maps centred first at `p`, then at `q`. -/
private def prod (p q : Pt) : FracMap := (F.chord p).thenMap (F.chord q)

private def test (f : FracMap) (z : Pt) : ℝ :=
  (f.a - f.d) * F.Y z + f.b * F.X z - f.c * F.Z z

private theorem test_eq (p q z : Pt) : F.test (F.prod p q) z = F.r^2 * F.m^3 *
    ((p.1 - z.1) * (q.2 - z.2) - (p.2 - z.2) * (q.1 - z.1)) := by
  simp only [test, prod, chord, FracMap.thenMap, X, Y, Z, tangent]
  ring

private theorem test_zero {p q z : Pt} (hne : p.1 ≠ q.1) (h : F.test (F.prod p q) z = 0) :
    ht z (ln p q).1 = (ln p q).2 := by
  rw [test_eq] at h
  have he := (mul_eq_zero.1 h).resolve_left (mul_ne_zero (pow_ne_zero 2 F.hr) (pow_ne_zero 3 F.hm))
  simp only [ht, ln, slp]
  field_simp [sub_ne_zero.2 hne]
  linear_combination -he

private theorem cancel_first {f g h : FracMap} (hf : f.det ≠ 0)
    (he : (f.thenMap g).Scales (f.thenMap h)) : g.Scales h := by
  obtain ⟨r, ha, hb, hc, hd⟩ := he
  simp only [FracMap.thenMap] at ha hb hc hd
  refine ⟨r, ?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hf <;> unfold FracMap.det
  · linear_combination f.d * ha - f.c * hb
  · linear_combination f.a * hb - f.b * ha
  · linear_combination f.d * hc - f.c * hd
  · linear_combination f.a * hd - f.b * hc

private theorem chord_inj (hP : Gen P) {q q' : Pt} (hq : q ∈ P) (hq' : q' ∈ P)
    (he : (F.chord q).Scales (F.chord q')) : q = q' := by
  obtain ⟨r, hy, hz, hx, -⟩ := he
  simp only [chord, X, Y, Z] at hy hz hx
  have hr : r = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero F.hr (pow_ne_zero 2 F.hm))
    linear_combination F.b * hy + F.c * hx - F.r * hz
  rw [hr, one_mul] at hy
  exact hP (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hq')
    (sub_left_inj.1 (mul_left_cancel₀ F.hr hy))

/-- A composition determines its two centres if the first is on a prescribed line, off the
conic, and the second is off that line. -/
private theorem prod_inj (hP : Gen P) {p q p' q' v : Pt}
    (hp : p ∈ P) (hq : q ∈ P) (hp' : p' ∈ P) (hq' : q' ∈ P)
    (hpv : ht p v.1 = v.2) (hqv : ht q v.1 ≠ v.2) (hpv' : ht p' v.1 = v.2)
    (hd : (F.chord p).det ≠ 0) (h : (F.prod p q).Scales (F.prod p' q')) : p = p' ∧ q = q' := by
  have hne : p.1 ≠ q.1 := hP.ne hp hq (fun e => hqv (e ▸ hpv))
  have hpp : p = p' := by
    obtain ⟨r, h1, h2, h3, h4⟩ := h
    have eq : F.test (F.prod p q) p' = r * F.test (F.prod p' q') p' := by
      unfold test
      rw [h1, h2, h3, h4]
      ring
    have h1' := F.test_zero (z := p') hne (by rw [eq, test_eq]; ring)
    by_contra hpp
    have e := meet hP hp hp' hpp hpv hpv' (ht_ln_left p q) h1'
    exact hqv (by rw [e]; exact ht_ln_right hne)
  subst p'
  exact ⟨rfl, F.chord_inj hP hq hq' (cancel_first hd h)⟩

end ChordFrame

/-!
## Centres on and off one line
-/

open Classical in
private noncomputable def missing (S : Finset ℝ) (f : FracMap) : Finset ℝ :=
  S.filter fun x => ¬ ∃ y ∈ S, f.Maps x y

private theorem missing_prod (S : Finset ℝ) (f g : FracMap) (hf : f.det ≠ 0) :
    (missing S (f.thenMap g)).card ≤ (missing S f).card + (missing S g).card := by
  classical
  let B := missing S (f.thenMap g) \ missing S f
  have hB : B.card ≤ (missing S g).card := by
    refine card_le_of_rel (fun x y => f.Maps x y) ?_ (fun _ _ _ _ _ h k =>
      FracMap.Maps.injective hf h k)
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hx, hn⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hy, he⟩ : ∃ y ∈ S, f.Maps x y := by
      by_contra hc
      exact h (Finset.mem_filter.2 ⟨hx, hc⟩)
    refine ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩, he⟩
    rintro ⟨z, hz, h⟩
    exact hn ⟨z, hz, he.thenMap h⟩
  have : (missing S (f.thenMap g)).card ≤ B.card + (missing S f).card :=
    Finset.card_le_card_sdiff_add_card
  omega

private theorem missing_chord {P A : Finset Pt} {k : Pt → ℕ} (hF : Few P k) (hA : ConicSet P A)
    {F : ChordFrame} (he : F.Fits P A) {p : Pt} (hp : p ∈ P) (hpA : p ∉ A) :
    (missing ((A.erase F.o).image F.par) (F.chord p)).card ≤ 6 * k p + 2 := by
  classical
  obtain ⟨hAP, hA, q, hq0, hq, heq⟩ := hA
  let U := A.filter fun x => ∀ y ∈ A, ht y (ln p x).1 = (ln p x).2 → y = x
  have hu : U.card ≤ 6 * k p := pair_conic hF.1 hAP hA hq0 hq heq hp hpA (hF.2.2.1 p hp)
    (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.1 hx).2)
  have hpo := hF.1.ne hp (hAP he.1) (fun e => hpA (e ▸ he.1))
  have hsub : missing ((A.erase F.o).image F.par) (F.chord p) ⊆
      (U ∪ ptsOn A (ln p F.o)).image F.par := by
    intro t ht
    obtain ⟨ht, hn⟩ := Finset.mem_filter.1 ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    have hxa := Finset.mem_of_mem_erase hx
    refine Finset.mem_image.2 ⟨x, ?_, rfl⟩
    by_cases hl : x ∈ ptsOn A (ln p F.o)
    · exact Finset.mem_union_right _ hl
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxa, fun y hy h => ?_⟩)
    by_contra hyx
    have hyo : y ≠ F.o := by
      intro e
      subst y
      have ep := eq_ln hpo (ht_ln_left p x) h
      have hpx := hF.1.ne hp (hAP hxa) (fun e => hpA (e ▸ hxa))
      exact hl (mem_ptsOn.2 ⟨hxa, by rw [← ep]; exact ht_ln_right hpx⟩)
    have hy' := Finset.mem_erase.2 ⟨hyo, hy⟩
    exact hn ⟨_, Finset.mem_image_of_mem _ hy', ChordFrame.maps_chord hF.1 hAP he hp hpA hx hy'
      (Ne.symm hyx) h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hu (hA _))))

private theorem many_centres {P A B : Finset Pt} {k : Pt → ℕ} (hF : Few P k)
    (hBP : B ⊆ P) (hBA : (B ∩ A).card ≤ 2) {M : ℕ} (hv : P.card ≤ M * B.card)
    (hn : 12 * M < P.card) : ∃ D : Finset Pt, P.card ≤ 2 * M * D.card ∧
      ∀ p ∈ D, p ∈ B ∧ p ∉ A ∧ k p ≤ 24340 * M := by
  classical
  let H := B.filter fun p => 24340 * M < k p
  have hH : 4 * H.card ≤ B.card := by
    have he : H.card * (24340 * M + 1) ≤ 6085 * P.card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum (g := k) fun p hp => (Finset.mem_filter.1 hp).2).trans
        ((Finset.sum_le_sum_of_subset (show H ⊆ P from (Finset.filter_subset _ _).trans hBP)).trans
          hF.2.2.2)
    by_contra! hc
    nlinarith [Nat.mul_le_mul_left M hc.le]
  let D := B \ (H ∪ (B ∩ A))
  have bh : B.card ≤ D.card + (H ∪ (B ∩ A)).card := Finset.card_le_card_sdiff_add_card
  have hd : B.card ≤ 2 * D.card := by
    have hb : 12 < B.card := by
      by_contra! h
      exact (not_le.2 hn) (hv.trans ((Nat.mul_le_mul_left _ h).trans_eq (mul_comm _ _)))
    have := Finset.card_union_le H (B ∩ A)
    omega
  refine ⟨D, hv.trans ((Nat.mul_le_mul_left _ hd).trans_eq (by ring)), fun p hp => ?_⟩
  obtain ⟨hp, hn⟩ := Finset.mem_sdiff.1 hp
  simp only [Finset.mem_union, not_or] at hn
  exact ⟨hp, fun h => hn.2 (Finset.mem_inter.2 ⟨hp, h⟩),
    le_of_not_gt fun h => hn.1 (Finset.mem_filter.2 ⟨hp, h⟩)⟩

/-- If a line and a conic each carry a fixed proportion of the points, then fewer than any
fixed proportion can be off both for sufficiently large sets with few ordinary lines. -/
private theorem conic_centres (M : ℕ) : ∃ N : ℕ, ∀ P : Finset Pt, ∀ k : Pt → ℕ, Few P k →
    ∀ A v, ConicSet P A → P.card ≤ M * A.card → P.card ≤ M * (ptsOn P v).card →
    P.card ≤ M * (offAv P A v).card → P.card < N := by
  classical
  refine ⟨536870912 * M * M + 100 * M + 1, fun P k hF A v hA hMA hv hw => ?_⟩
  by_contra! hn
  have hn' : 12 * M < P.card := by omega
  have hc : 24 * (24340 * M) + 100 ≤ A.card := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left M h.le]
  have hDA : (ptsOn P v ∩ A).card ≤ 2 := by
    refine le_trans (Finset.card_le_card fun x hx => ?_) (hA.2.1 v)
    obtain ⟨hx, ha⟩ := Finset.mem_inter.1 hx
    exact mem_ptsOn.2 ⟨ha, (mem_ptsOn.1 hx).2⟩
  have hEA : (offAv P A v ∩ A).card ≤ 2 := by
    have : offAv P A v ∩ A = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hx, ha⟩ := Finset.mem_inter.1 hx
      exact (mem_offAv.1 hx).2.1 ha
    simp [this]
  obtain ⟨D, hD, hd'⟩ := many_centres hF (fun _ h => (mem_ptsOn.1 h).1) hDA hv hn'
  obtain ⟨E, hE, he'⟩ := many_centres hF (fun _ h => (mem_offAv.1 h).1) hEA hw hn'
  have hd : ∀ p ∈ D, p ∈ P ∧ ht p v.1 = v.2 ∧ p ∉ A ∧ k p ≤ 24340 * M := by
    intro p hp
    obtain ⟨hp, h⟩ := hd' p hp
    exact ⟨(mem_ptsOn.1 hp).1, (mem_ptsOn.1 hp).2, h⟩
  have he : ∀ q ∈ E, q ∈ P ∧ ht q v.1 ≠ v.2 ∧ q ∉ A ∧ k q ≤ 24340 * M := by
    intro q hq
    obtain ⟨hq, h⟩ := he' q hq
    exact ⟨(mem_offAv.1 hq).1, (mem_offAv.1 hq).2.2, h⟩
  obtain ⟨F, hf⟩ := ChordFrame.exists_frame hF.1 hA (by omega)
  let S := (A.erase F.o).image F.par
  have hs : S.card + 1 = A.card := by
    unfold S
    rw [Finset.card_image_of_injOn (ChordFrame.par_inj hF.1 hA.1 hf)]
    exact Finset.card_erase_add_one hf.1
  have hdet : ∀ p ∈ P, p ∉ A → (F.chord p).det ≠ 0 :=
    fun p hp hn e => hn ((hf.2 p hp).1 e)
  have hcard : (D ×ˢ E).card ≤ 134217728 * S.card := by
    refine FracMap.family_bound _ S (by omega) (fun i : Pt × Pt => F.prod i.1 i.2) ?_ ?_ ?_
    · rintro ⟨p, q⟩ h
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 h
      obtain ⟨hp, -, hpa, -⟩ := hd p hp
      obtain ⟨hq, -, hqa, -⟩ := he q hq
      rw [ChordFrame.prod, FracMap.det_thenMap]
      exact mul_ne_zero (hdet p hp hpa) (hdet q hq hqa)
    · rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 h
      obtain ⟨hp', hq'⟩ := Finset.mem_product.1 h'
      obtain ⟨hp, hpv, hpa, -⟩ := hd p hp
      obtain ⟨hq, hqv, -⟩ := he q hq
      obtain ⟨hp', hpv', -⟩ := hd p' hp'
      obtain ⟨hq', -⟩ := he q' hq'
      obtain ⟨rfl, rfl⟩ := F.prod_inj hF.1 hp hq hp' hq' hpv hqv hpv'
        (hdet p hp hpa) e
      rfl
    · rintro ⟨p, q⟩ h
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 h
      obtain ⟨hp, -, hpa, hkp⟩ := hd p hp
      obtain ⟨hq, -, hqa, hkq⟩ := he q hq
      have hp' : (missing S (F.chord p)).card ≤ 6 * k p + 2 := missing_chord hF hA hf hp hpa
      have hq' : (missing S (F.chord q)).card ≤ 6 * k q + 2 := missing_chord hF hA hf hq hqa
      have hb : (missing S (F.prod p q)).card ≤ 6 * k p + 2 + (6 * k q + 2) :=
        (missing_prod S _ _ (hdet p hp hpa)).trans (Nat.add_le_add hp' hq')
      have hy := Finset.card_filter_add_card_filter_not (s := S)
        (fun x => ∃ y ∈ S, (F.prod p q).Maps x y)
      unfold missing at hb
      simp only
      omega
  rw [Finset.card_product] at hcard
  have hSP : S.card ≤ P.card := by have := Finset.card_le_card hA.1; omega
  have hb : P.card * P.card ≤ 536870912 * M * M * P.card := by
    calc
      _ ≤ 2 * M * D.card * (2 * M * E.card) := Nat.mul_le_mul hD hE
      _ = 4 * M * M * (D.card * E.card) := by ring
      _ ≤ 4 * M * M * (134217728 * P.card) := Nat.mul_le_mul_left _
        (hcard.trans (Nat.mul_le_mul_left _ hSP))
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right hb (show 0 < P.card by omega)
  omega

/-!
## Bookkeeping of ordinary lines for a conic set and a line
-/

/-- The point `x` lies on the line through `a` and `b`. -/
private def On (x a b : Pt) : Prop := ht x (ln a b).1 = (ln a b).2

open Classical in
/-- The singles: pairs `(a, d)` whose line meets `A` only at `a`. -/
private noncomputable def sing (A D : Finset Pt) : Finset (Pt × Pt) :=
  (A ×ˢ D).filter fun x => ∀ b ∈ A, On b x.1 x.2 → b = x.1

open Classical in
/-- The free chords, as ordered pairs: chords of `A` missing `D`. -/
private noncomputable def free (A D : Finset Pt) : Finset (Pt × Pt) :=
  A.offDiag.filter fun x => ∀ d ∈ D, ¬ On d x.1 x.2

open Classical in
private theorem sum_singles_free {A D : Finset Pt} (hA : ∀ w, (ptsOn A w).card ≤ 2)
    (hG : Gen (A ∪ D))
    {v : Pt} (hD : ∀ d ∈ D, ht d v.1 = v.2) (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    (sing A D).card + A.card * (A.card - 1) = A.card * D.card + (free A D).card := by
  have h1 : (sing A D).card = ∑ a ∈ A,
      (D.filter fun d => ∀ b ∈ A, ht b (ln a d).1 = (ln a d).2 → b = a).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      exact Finset.mem_sigma.2 ⟨h1, Finset.mem_filter.2 ⟨h2, h⟩⟩
    · intro x _ y _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨a, d⟩ h
      obtain ⟨ha, hd⟩ := Finset.mem_sigma.1 h
      obtain ⟨hd, h⟩ := Finset.mem_filter.1 hd
      exact ⟨(a, d), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hd⟩, h⟩, rfl⟩
  have h2 : (free A D).card = ∑ a ∈ A,
      ((A.erase a).filter fun b => ∀ d ∈ D, ¬ ht d (ln a b).1 = (ln a b).2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hx
      exact Finset.mem_sigma.2 ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Ne.symm h3, h2⟩, h⟩⟩
    · intro x _ y _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨a, b⟩ h
      obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 h
      obtain ⟨hb, h⟩ := Finset.mem_filter.1 hb
      obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
      exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨ha, hb, Ne.symm hba⟩, h⟩, rfl⟩
  rw [h1, h2]
  have h3 : ∀ a ∈ A, (D.filter fun d => ∀ b ∈ A, ht b (ln a d).1 = (ln a d).2 → b = a).card +
      (A.card - 1) = D.card + ((A.erase a).filter fun b => ∀ d ∈ D,
        ¬ ht d (ln a b).1 = (ln a b).2).card := fun a ha => singles_free hA hG hD hAv ha
  have := Finset.sum_congr rfl h3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at this
  linarith

open Classical in
/-- Seen from a point `e` off the line `v`: the points of `D ⊆ v` whose line to `e` meets `A`
number at most the points of `A` alone on their line through `e` (and meeting `D`), plus half of
those sharing their line through `e` with another point of `A` (and meeting `D`). -/
private theorem two_Dm_le {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {v e : Pt} (he : e ∈ P) (heA : e ∉ A) (hev : ¬ ht e v.1 = v.2) :
    2 * ((ptsOn P v).filter fun d => ∃ a ∈ A, On a e d).card ≤
      2 * (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ ptsOn P v, On d e a).card +
      (A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∃ d ∈ ptsOn P v, On d e a).card := by
  set D := ptsOn P v
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have hed : ∀ d ∈ D, e.1 ≠ d.1 := fun d hd =>
    hP.ne he (hmD d hd).1 fun h => hev (h ▸ (hmD d hd).2)
  have hea : ∀ a ∈ A, e.1 ≠ a.1 := fun a ha => hP.ne he (hAP ha) fun h => heA (h ▸ ha)
  -- lines through `e`: the point `x` on the line `e y` gives the same line
  have same : ∀ x y : Pt, e.1 ≠ x.1 → e.1 ≠ y.1 → On x e y → ln e x = ln e y := fun x y hx hy h =>
    (eq_ln hx (ht_ln_left e x) (ht_ln_right hx)).trans (eq_ln hx (ht_ln_left e y) h).symm
  have udD : ∀ d ∈ D, ∀ d' ∈ D, ln e d = ln e d' → d = d' := by
    intro d hd d' hd' h
    by_contra hdd
    have e1 := eq_ln (hP.ne (hmD d hd).1 (hmD d' hd').1 hdd) (hmD d hd).2 (hmD d' hd').2
    have e2 := eq_ln (hP.ne (hmD d hd).1 (hmD d' hd').1 hdd) (ht_ln_right (hed d hd))
      (by rw [h]; exact ht_ln_right (hed d' hd'))
    exact hev (by rw [e1, ← e2]; exact ht_ln_left e d)
  set Dm1 := D.filter fun d => ∃ a ∈ A, On a e d ∧ ∀ b ∈ A, On b e d → b = a
  set Dm2 := D.filter fun d => ∃ a ∈ A, ∃ a' ∈ A, a.1 < a'.1 ∧ On a e d ∧ On a' e d
  set A1 := A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a
  set A2 := A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∃ d ∈ D, On d e a
  have hsplit : (D.filter fun d => ∃ a ∈ A, On a e d) ⊆ Dm1 ∪ Dm2 := by
    intro d hd
    obtain ⟨hdD, a, ha, hal⟩ := Finset.mem_filter.1 hd
    by_cases h : ∀ b ∈ A, On b e d → b = a
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hdD, a, ha, hal, h⟩)
    · push Not at h
      obtain ⟨b, hb, hbl, hba⟩ := h
      rcases lt_or_gt_of_ne (hP.ne (hAP ha) (hAP hb) (Ne.symm hba)) with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hdD, a, ha, b, hb, h, hal, hbl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hdD, b, hb, a, ha, h, hbl, hal⟩)
  have h1 : Dm1.card ≤ A1.card := by
    refine card_le_of_rel (fun d a => a ∈ A ∧ On a e d) ?_ ?_
    · intro d hd
      obtain ⟨hdD, a, ha, hal, huniq⟩ := Finset.mem_filter.1 hd
      have e1 := same a d (hea a ha) (hed d hdD) hal
      refine ⟨a, Finset.mem_filter.2 ⟨ha, fun b hb hbl => huniq b hb (by
        unfold On at hbl ⊢; rw [← e1]; exact hbl), d, hdD, by
          unfold On; rw [e1]; exact ht_ln_right (hed d hdD)⟩, ha, hal⟩
    · rintro d hd d' hd' a ⟨ha, h1⟩ ⟨-, h2⟩
      exact udD d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1
        ((same a d (hea a ha) (hed d (Finset.mem_filter.1 hd).1) h1).symm.trans
          (same a d' (hea a ha) (hed d' (Finset.mem_filter.1 hd').1) h2))
  -- the lower and the upper point of `A` on the lines meeting `A` twice
  set A2lo := A2.filter fun a => ∃ a' ∈ A, a.1 < a'.1 ∧ On a' e a
  set A2hi := A2.filter fun a => ∃ a' ∈ A, a'.1 < a.1 ∧ On a' e a
  have hlo : Dm2.card ≤ A2lo.card := by
    refine card_le_of_rel (fun d a => a ∈ A ∧ On a e d) ?_ ?_
    · intro d hd
      obtain ⟨hdD, a, ha, a', ha', hlt, hal, ha'l⟩ := Finset.mem_filter.1 hd
      have e1 := same a d (hea a ha) (hed d hdD) hal
      have ha'a : On a' e a := by unfold On at ha'l ⊢; rw [e1]; exact ha'l
      have hda : On d e a := by unfold On; rw [e1]; exact ht_ln_right (hed d hdD)
      refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ha, ⟨a', ha', fun h => by
        rw [h] at hlt; exact lt_irrefl _ hlt, ha'a⟩, d, hdD, hda⟩, a', ha', hlt, ha'a⟩, ha, hal⟩
    · rintro d hd d' hd' a ⟨ha, h1⟩ ⟨-, h2⟩
      exact udD d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1
        ((same a d (hea a ha) (hed d (Finset.mem_filter.1 hd).1) h1).symm.trans
          (same a d' (hea a ha) (hed d' (Finset.mem_filter.1 hd').1) h2))
  have hhi : Dm2.card ≤ A2hi.card := by
    refine card_le_of_rel (fun d a => a ∈ A ∧ On a e d) ?_ ?_
    · intro d hd
      obtain ⟨hdD, a, ha, a', ha', hlt, hal, ha'l⟩ := Finset.mem_filter.1 hd
      have e1 := same a' d (hea a' ha') (hed d hdD) ha'l
      have haa' : On a e a' := by unfold On at hal ⊢; rw [e1]; exact hal
      have hda : On d e a' := by unfold On; rw [e1]; exact ht_ln_right (hed d hdD)
      refine ⟨a', Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ha', ⟨a, ha, fun h => by
        rw [h] at hlt; exact lt_irrefl _ hlt, haa'⟩, d, hdD, hda⟩, a, ha, hlt, haa'⟩, ha', ha'l⟩
    · rintro d hd d' hd' a ⟨ha, h1⟩ ⟨-, h2⟩
      exact udD d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1
        ((same a d (hea a ha) (hed d (Finset.mem_filter.1 hd).1) h1).symm.trans
          (same a d' (hea a ha) (hed d' (Finset.mem_filter.1 hd').1) h2))
  have hdisj : Disjoint A2lo A2hi := by
    rw [Finset.disjoint_left]
    intro a hlo' hhi'
    obtain ⟨ha2, a', ha', h1, h1l⟩ := Finset.mem_filter.1 hlo'
    obtain ⟨-, a'', ha'', h2, h2l⟩ := Finset.mem_filter.1 hhi'
    have haA := (Finset.mem_filter.1 ha2).1
    have hsub : ({a'', a, a'} : Finset Pt) ⊆ ptsOn A (ln e a) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [mem_ptsOn.2 ⟨ha'', h2l⟩, mem_ptsOn.2 ⟨haA, ht_ln_right (hea y haA)⟩,
        mem_ptsOn.2 ⟨ha', h1l⟩]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨a'', a, a', fun h => by rw [h] at h2; exact lt_irrefl _ h2,
      fun h => by rw [h] at h2; linarith,
        fun h => by rw [h] at h1; exact lt_irrefl _ h1, rfl⟩] at hc
    have := hA (ln e a)
    omega
  have hU : (A2lo ∪ A2hi).card ≤ A2.card := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hdisj] at hU
  have := (Finset.card_le_card hsplit).trans (Finset.card_union_le Dm1 Dm2)
  omega

open Classical in
/-- The ordinary lines through a point of `A` and a point of the line. -/
private noncomputable def O1 (P A : Finset Pt) (v : Pt) : Finset Pt :=
  (ordl P).filter fun w => ∃ a ∈ A, ∃ d ∈ ptsOn P v, ptsOn P w = {a, d}

open Classical in
/-- The singles are ordinary lines, unless a point off `A` and `v` spoils them. -/
private theorem card_sing_le {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P) {v : Pt}
    (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    (sing A (ptsOn P v)).card ≤ (O1 P A v).card + ∑ e ∈ offAv P A v,
      (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ ptsOn P v, On d e a).card := by
  set D := ptsOn P v
  set E := offAv P A v
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have had : ∀ a ∈ A, ∀ d ∈ D, a.1 ≠ d.1 := fun a ha d hd =>
    hP.ne (hAP ha) (hmD d hd).1 fun h => hAv a ha (h ▸ (hmD d hd).2)
  -- a line through `a` meets `v` at most once
  have uD : ∀ a ∈ A, ∀ d ∈ D, ∀ d' ∈ D, ln a d = ln a d' → d = d' := by
    intro a ha d hd d' hd' h
    by_contra hdd
    have e1 := eq_ln (hP.ne (hmD d hd).1 (hmD d' hd').1 hdd) (hmD d hd).2 (hmD d' hd').2
    have e2 := eq_ln (hP.ne (hmD d hd).1 (hmD d' hd').1 hdd) (ht_ln_right (had a ha d hd))
      (by rw [h]; exact ht_ln_right (had a ha d' hd'))
    exact hAv a ha (by rw [e1, ← e2]; exact ht_ln_left a d)
  set Sg := sing A D
  set Bad := Sg.filter fun x => ∃ e ∈ E, On e x.1 x.2
  have hsplit : Bad.card + (Sg.filter fun x => ¬ ∃ e ∈ E, On e x.1 x.2).card = Sg.card :=
    Finset.card_filter_add_card_filter_not (s := Sg) (fun x => ∃ e ∈ E, On e x.1 x.2)
  have hgood : (Sg.filter fun x => ¬ ∃ e ∈ E, On e x.1 x.2).card ≤ (O1 P A v).card := by
    refine card_le_of_rel (fun x w => w = ln x.1 x.2) ?_ ?_
    · rintro ⟨a, d⟩ hx
      obtain ⟨hx, hE⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, hsg⟩ := Finset.mem_filter.1 hx
      obtain ⟨ha, hd⟩ := Finset.mem_product.1 hx
      simp only at hsg hE ha hd
      have hpts : ptsOn P (ln a d) = {a, d} := by
        ext z
        simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hzl⟩
          by_cases hzA : z ∈ A
          · exact Or.inl (hsg z hzA hzl)
          by_cases hzv : ht z v.1 = v.2
          · right
            by_contra hzd
            have e1 := eq_ln (hP.ne hz (hmD d hd).1 hzd) hzv (hmD d hd).2
            have e2 := eq_ln (hP.ne hz (hmD d hd).1 hzd) hzl (ht_ln_right (had a ha d hd))
            exact hAv a ha (by rw [e1, ← e2]; exact ht_ln_left a d)
          · exact absurd hzl (fun h => hE ⟨z, mem_offAv.2 ⟨hz, hzA, hzv⟩, h⟩)
        · rintro (rfl | rfl)
          exacts [⟨hAP ha, ht_ln_left _ _⟩, ⟨(hmD z hd).1, ht_ln_right (had a ha z hd)⟩]
      have hne : a ≠ d := fun h => had a ha d hd (h ▸ rfl)
      exact ⟨ln a d, Finset.mem_filter.2 ⟨mem_ordl.2 ⟨ln_mem_verts hP (hAP ha) (hmD d hd).1 hne,
        by rw [hpts]; exact Finset.card_pair hne⟩, a, ha, d, hd, hpts⟩, rfl⟩
    · rintro ⟨a, d⟩ hx ⟨a', d'⟩ hx' w h1 h2
      obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx', -⟩ := Finset.mem_filter.1 hx'
      obtain ⟨hx, hsg⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx', hsg'⟩ := Finset.mem_filter.1 hx'
      obtain ⟨ha, hd⟩ := Finset.mem_product.1 hx
      obtain ⟨ha', hd'⟩ := Finset.mem_product.1 hx'
      simp only at h1 h2 hsg hsg' ha hd ha' hd'
      have e : ln a d = ln a' d' := h1.symm.trans h2
      have haa : a' = a := hsg a' ha' (by unfold On; rw [e]; exact ht_ln_left _ _)
      subst haa
      rw [uD a' ha d hd d' hd' e]
  have hbad : Bad.card ≤ (E.sigma fun e => A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧
      ∃ d ∈ D, On d e a).card := by
    refine card_le_of_rel (fun x i => i.1 ∈ E ∧ i.2 = x.1 ∧ On i.1 x.1 x.2) ?_ ?_
    · rintro ⟨a, d⟩ hx
      obtain ⟨hx, e, he, hel⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, hsg⟩ := Finset.mem_filter.1 hx
      obtain ⟨ha, hd⟩ := Finset.mem_product.1 hx
      simp only at hsg hel ha hd
      obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
      have hea : a.1 ≠ e.1 := hP.ne (hAP ha) heP fun h => heA (h ▸ ha)
      have e1 : ln a d = ln a e := eq_ln hea (ht_ln_left a d) hel
      have e2 : ln e a = ln a d := (ln_comm hea).symm.trans e1.symm
      refine ⟨⟨e, a⟩, Finset.mem_sigma.2 ⟨he, Finset.mem_filter.2 ⟨ha, fun b hb hbl => hsg b hb
        (by unfold On at hbl ⊢; rw [← e2]; exact hbl), d, hd, by
          unfold On; rw [e2]; exact ht_ln_right (had a ha d hd)⟩⟩, he, rfl, hel⟩
    · rintro ⟨a, d⟩ hx ⟨a', d'⟩ hx' ⟨e, b⟩ ⟨he, h1, h1'⟩ ⟨-, h2, h2'⟩
      simp only at he h1 h1' h2 h2'
      subst h1
      subst h2
      obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx', -⟩ := Finset.mem_filter.1 hx'
      obtain ⟨ha, hd⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hx).1
      obtain ⟨-, hd'⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hx').1
      simp only at ha hd hd'
      obtain ⟨heP, heA, -⟩ := mem_offAv.1 he
      have hea : b.1 ≠ e.1 := hP.ne (hAP ha) heP fun h => heA (h ▸ ha)
      have e1 : ln b d = ln b e := eq_ln hea (ht_ln_left b d) h1'
      have e2 : ln b d' = ln b e := eq_ln hea (ht_ln_left b d') h2'
      rw [uD b ha d hd d' hd' (e1.trans e2.symm)]
  have hsig := Finset.card_sigma E fun e => A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧
      ∃ d ∈ D, On d e a
  omega

open Classical in
/-- The ordinary chords of `A`. -/
private noncomputable def O2 (P A : Finset Pt) : Finset Pt :=
  (ordl P).filter fun w => ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ ptsOn P w = {a, a'}

open Classical in
/-- Free chords are ordinary lines, unless a point off `A` and `v` spoils them. -/
private theorem card_free_le {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {v : Pt} :
    (free A (ptsOn P v)).card ≤ 2 * (O2 P A).card + ∑ e ∈ offAv P A v,
      (A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∀ d ∈ ptsOn P v, ¬ On d e a).card := by
  set D := ptsOn P v
  set E := offAv P A v
  have hx : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.1 ≠ b.1 := fun a ha b hb h => hP.ne (hAP ha) (hAP hb) h
  have three : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → On c a b → c = b := by
    intro a ha b hb c hc hab hac hl
    by_contra hcb
    have hsub : ({a, b, c} : Finset Pt) ⊆ ptsOn A (ln a b) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h | h
      · rw [h]; exact mem_ptsOn.2 ⟨ha, ht_ln_left _ _⟩
      · rw [h]; exact mem_ptsOn.2 ⟨hb, ht_ln_right (hx a ha b hb hab)⟩
      · rw [h]; exact mem_ptsOn.2 ⟨hc, hl⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, Ne.symm hcb, rfl⟩] at h1
    have := hA (ln a b)
    omega
  set Fr := free A D
  set Bad := Fr.filter fun x => ∃ e ∈ E, On e x.1 x.2
  have hsplit : Bad.card + (Fr.filter fun x => ¬ ∃ e ∈ E, On e x.1 x.2).card = Fr.card :=
    Finset.card_filter_add_card_filter_not (s := Fr) (fun x => ∃ e ∈ E, On e x.1 x.2)
  have hgood : (Fr.filter fun x => ¬ ∃ e ∈ E, On e x.1 x.2).card ≤ 2 * (O2 P A).card := by
    have h1 : (Fr.filter fun x => ¬ ∃ e ∈ E, On e x.1 x.2).card ≤
        ((O2 P A).sigma fun w => ptsOn P w).card := by
      refine card_le_of_rel (fun x i => i.1 = ln x.1 x.2 ∧ i.2 = x.1) ?_ ?_
      · rintro ⟨a, b⟩ h
        obtain ⟨h, hE⟩ := Finset.mem_filter.1 h
        obtain ⟨h, hfr⟩ := Finset.mem_filter.1 h
        obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 h
        simp only at hE hfr ha hb hab
        have hpts : ptsOn P (ln a b) = {a, b} := by
          ext z
          simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hzl⟩
            by_cases hzA : z ∈ A
            · by_cases hza : z = a
              · exact Or.inl hza
              · exact Or.inr (three a ha b hb z hzA hab (Ne.symm hza) hzl)
            by_cases hzv : ht z v.1 = v.2
            · exact absurd hzl (hfr z (mem_ptsOn.2 ⟨hz, hzv⟩))
            · exact absurd hzl (fun h => hE ⟨z, mem_offAv.2 ⟨hz, hzA, hzv⟩, h⟩)
          · rintro (h | h)
            · rw [h]; exact ⟨hAP ha, ht_ln_left _ _⟩
            · rw [h]; exact ⟨hAP hb, ht_ln_right (hx a ha b hb hab)⟩
        exact ⟨⟨ln a b, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_ordl.2
          ⟨ln_mem_verts hP (hAP ha) (hAP hb) hab, by rw [hpts]; exact Finset.card_pair hab⟩,
          a, ha, b, hb, hab, hpts⟩, mem_ptsOn.2 ⟨hAP ha, ht_ln_left _ _⟩⟩, rfl, rfl⟩
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' ⟨w, x⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
        simp only at h1 h2 h1' h2'
        subst h2
        subst h2'
        obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1
          (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
        obtain ⟨-, hb', hab'⟩ := Finset.mem_offDiag.1
          (Finset.mem_filter.1 (Finset.mem_filter.1 h').1).1
        simp only at ha hb hab hb' hab'
        have e : ln x b = ln x b' := h1.symm.trans h1'
        have := three x ha b hb b' hb' hab hab' (by
          unfold On; rw [e]; exact ht_ln_right (hx x ha b' hb' hab'))
        rw [this]
    have h2 : ((O2 P A).sigma fun w => ptsOn P w).card = 2 * (O2 P A).card := by
      rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 2) fun w hw =>
        (mem_ordl.1 (by unfold O2 at hw; exact (Finset.mem_filter.1 hw).1)).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    omega
  have hbad : Bad.card ≤ (E.sigma fun e => A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧
      ∀ d ∈ D, ¬ On d e a).card := by
    refine card_le_of_rel (fun x i => i.1 ∈ E ∧ i.2 = x.1 ∧ On i.1 x.1 x.2) ?_ ?_
    · rintro ⟨a, b⟩ h
      obtain ⟨h, e, he, hel⟩ := Finset.mem_filter.1 h
      obtain ⟨h, hfr⟩ := Finset.mem_filter.1 h
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 h
      simp only at hel hfr ha hb hab
      obtain ⟨heP, heA, -⟩ := mem_offAv.1 he
      have hea : a.1 ≠ e.1 := hP.ne (hAP ha) heP fun h => heA (h ▸ ha)
      have e1 : ln a b = ln a e := eq_ln hea (ht_ln_left a b) hel
      have e2 : ln e a = ln a b := (ln_comm hea).symm.trans e1.symm
      refine ⟨⟨e, a⟩, Finset.mem_sigma.2 ⟨he, Finset.mem_filter.2 ⟨ha, ⟨b, hb, Ne.symm hab, by
        unfold On; rw [e2]; exact ht_ln_right (hx a ha b hb hab)⟩, fun d hd hdl => hfr d hd (by
          unfold On at hdl ⊢; rw [← e2]; exact hdl)⟩⟩, he, rfl, hel⟩
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' ⟨e, c⟩ ⟨he, h1, h1'⟩ ⟨-, h2, h2'⟩
      simp only at he h1 h1' h2 h2'
      subst h1
      subst h2
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
      obtain ⟨-, hb', hab'⟩ := Finset.mem_offDiag.1
        (Finset.mem_filter.1 (Finset.mem_filter.1 h').1).1
      simp only at ha hb hab hb' hab'
      obtain ⟨heP, heA, -⟩ := mem_offAv.1 he
      have hea : c.1 ≠ e.1 := hP.ne (hAP ha) heP fun h => heA (h ▸ ha)
      have e1 : ln c b = ln c e := eq_ln hea (ht_ln_left c b) h1'
      have e2 : ln c b' = ln c e := eq_ln hea (ht_ln_left c b') h2'
      have := three c ha b hb b' hb' hab hab' (by
        unfold On; rw [e1, ← e2]; exact ht_ln_right (hx c ha b' hb' hab'))
      rw [this]
  have hsig := Finset.card_sigma E fun e => A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧
      ∀ d ∈ D, ¬ On d e a
  omega

open Classical in
/-- The ordinary lines through a point off `A` and `v`. -/
private noncomputable def O3 (P A : Finset Pt) (v : Pt) : Finset Pt :=
  (ordl P).filter fun w => ∃ e ∈ offAv P A v, ht e w.1 = w.2

open Classical in
/-- Lines from a point off `A` and `v` to a point of `v` missing `A`, or to a point of `A` alone on
its line and missing `v`, are ordinary unless they hold a second point off `A` and `v`. -/
private theorem card_O3_ge {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P) {v : Pt}
    (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    ∑ e ∈ offAv P A v, (((ptsOn P v).filter fun d => ∀ b ∈ A, ¬ On b e d).card +
      (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∀ d ∈ ptsOn P v, ¬ On d e a).card) ≤
      (O3 P A v).card + (offAv P A v).card * (offAv P A v).card := by
  set D := ptsOn P v
  set E := offAv P A v
  set X : Pt → Finset Pt := fun e => (D.filter fun d => ∀ b ∈ A, ¬ On b e d) ∪
    (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∀ d ∈ D, ¬ On d e a)
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have hXcard : ∀ e, (X e).card = ((D.filter fun d => ∀ b ∈ A, ¬ On b e d).card +
      (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∀ d ∈ D, ¬ On d e a).card) := by
    intro e
    refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h1 h2 => ?_)
    exact hAv x (Finset.mem_filter.1 h2).1 (hmD x (Finset.mem_filter.1 h1).1).2
  have hXP : ∀ e, ∀ x ∈ X e, x ∈ P ∧ x ∉ E := by
    intro e x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(hmD x (Finset.mem_filter.1 h).1).1, fun h' => (mem_offAv.1 h').2.2
        (hmD x (Finset.mem_filter.1 h).1).2⟩
    · exact ⟨hAP (Finset.mem_filter.1 h).1, fun h' => (mem_offAv.1 h').2.1
        (Finset.mem_filter.1 h).1⟩
  set S := E.sigma X
  set Bd := S.filter fun i => ∃ e' ∈ E, e' ≠ i.1 ∧ On e' i.1 i.2
  have hsplit : Bd.card + (S.filter fun i => ¬ ∃ e' ∈ E, e' ≠ i.1 ∧ On e' i.1 i.2).card =
      S.card := Finset.card_filter_add_card_filter_not (s := S)
        (fun i => ∃ e' ∈ E, e' ≠ i.1 ∧ On e' i.1 i.2)
  have hS : S.card = ∑ e ∈ E, (X e).card := Finset.card_sigma _ _
  have hex : ∀ e ∈ E, ∀ x ∈ X e, e.1 ≠ x.1 := fun e he x hx =>
    hP.ne (mem_offAv.1 he).1 (hXP e x hx).1 fun h => (hXP e x hx).2 (h ▸ he)
  have hgood : (S.filter fun i => ¬ ∃ e' ∈ E, e' ≠ i.1 ∧ On e' i.1 i.2).card ≤ (O3 P A v).card := by
    refine card_le_of_rel (fun i w => w = ln i.1 i.2) ?_ ?_
    · rintro ⟨e, x⟩ h
      obtain ⟨h, hno⟩ := Finset.mem_filter.1 h
      obtain ⟨he, hx⟩ := Finset.mem_sigma.1 h
      simp only at hno he hx
      push Not at hno
      have hxe := hex e he x hx
      obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
      have hpts : ptsOn P (ln e x) = {e, x} := by
        ext z
        simp only [mem_ptsOn, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hzl⟩
          by_cases hzE : z ∈ E
          · by_contra hc
            push Not at hc
            exact hno z hzE hc.1 hzl
          rcases Finset.mem_union.1 hx with hx' | hx'
          · obtain ⟨hxD, hxA⟩ := Finset.mem_filter.1 hx'
            by_cases hzA : z ∈ A
            · exact absurd hzl (hxA z hzA)
            by_cases hzv : ht z v.1 = v.2
            · right
              by_contra hzx
              have e1 := eq_ln (hP.ne hz (hmD x hxD).1 hzx) hzv (hmD x hxD).2
              have e2 := eq_ln (hP.ne hz (hmD x hxD).1 hzx) hzl (ht_ln_right hxe)
              exact hev (by rw [e1, ← e2]; exact ht_ln_left e x)
            · exact absurd (mem_offAv.2 ⟨hz, hzA, hzv⟩) hzE
          · obtain ⟨hxA, hsg, hnoD⟩ := Finset.mem_filter.1 hx'
            by_cases hzA : z ∈ A
            · exact Or.inr (hsg z hzA hzl)
            by_cases hzv : ht z v.1 = v.2
            · exact absurd hzl (hnoD z (mem_ptsOn.2 ⟨hz, hzv⟩))
            · exact absurd (mem_offAv.2 ⟨hz, hzA, hzv⟩) hzE
        · rintro (h | h)
          · rw [h]; exact ⟨heP, ht_ln_left _ _⟩
          · rw [h]; exact ⟨(hXP e x hx).1, ht_ln_right hxe⟩
      have hne : e ≠ x := fun h => hxe (h ▸ rfl)
      exact ⟨ln e x, Finset.mem_filter.2 ⟨mem_ordl.2 ⟨ln_mem_verts hP heP (hXP e x hx).1 hne,
        by rw [hpts]; exact Finset.card_pair hne⟩, e, he, ht_ln_left _ _⟩, rfl⟩
    · rintro ⟨e, x⟩ h ⟨e', x'⟩ h' w h1 h2
      simp only at h1 h2
      obtain ⟨h, hno⟩ := Finset.mem_filter.1 h
      obtain ⟨h', hno'⟩ := Finset.mem_filter.1 h'
      obtain ⟨he, hx⟩ := Finset.mem_sigma.1 h
      obtain ⟨he', hx'⟩ := Finset.mem_sigma.1 h'
      simp only at hno hno' he hx he' hx'
      push Not at hno hno'
      have e1 : ln e x = ln e' x' := h1.symm.trans h2
      have hee : e' = e := by
        by_contra hc
        exact hno e' he' hc (by unfold On; rw [e1]; exact ht_ln_left _ _)
      subst hee
      have hxe' := hex e' he' x' hx'
      have hxe := hex e' he x hx
      have hx'l : On x' e' x := by unfold On; rw [e1]; exact ht_ln_right hxe'
      have hevv := (mem_offAv.1 he).2.2
      have hxx : x' = x := by
        rcases Finset.mem_union.1 hx with h1 | h1 <;> rcases Finset.mem_union.1 hx' with h2 | h2
        · obtain ⟨hxD, -⟩ := Finset.mem_filter.1 h1
          obtain ⟨hx'D, -⟩ := Finset.mem_filter.1 h2
          by_contra hc
          have f1 := eq_ln (hP.ne (hmD x' hx'D).1 (hmD x hxD).1 hc) (hmD x' hx'D).2 (hmD x hxD).2
          have f2 := eq_ln (hP.ne (hmD x' hx'D).1 (hmD x hxD).1 hc) hx'l (ht_ln_right hxe)
          exact hevv (by rw [f1, ← f2]; exact ht_ln_left e' x)
        · exact absurd hx'l ((Finset.mem_filter.1 h1).2 x' (Finset.mem_filter.1 h2).1)
        · exact absurd hx'l ((Finset.mem_filter.1 h1).2.2 x' (Finset.mem_filter.1 h2).1)
        · exact (Finset.mem_filter.1 h1).2.1 x' (Finset.mem_filter.1 h2).1 hx'l
      rw [hxx]
  have uX : ∀ e ∈ E, ∀ x ∈ X e, ∀ x' ∈ X e, On x' e x → x' = x := by
    intro e he x hx x' hx' hx'l
    have hxe := hex e he x hx
    have hevv := (mem_offAv.1 he).2.2
    rcases Finset.mem_union.1 hx with h1 | h1 <;> rcases Finset.mem_union.1 hx' with h2 | h2
    · obtain ⟨hxD, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨hx'D, -⟩ := Finset.mem_filter.1 h2
      by_contra hc
      have f1 := eq_ln (hP.ne (hmD x' hx'D).1 (hmD x hxD).1 hc) (hmD x' hx'D).2 (hmD x hxD).2
      have f2 := eq_ln (hP.ne (hmD x' hx'D).1 (hmD x hxD).1 hc) hx'l (ht_ln_right hxe)
      exact hevv (by rw [f1, ← f2]; exact ht_ln_left e x)
    · exact absurd hx'l ((Finset.mem_filter.1 h1).2 x' (Finset.mem_filter.1 h2).1)
    · exact absurd hx'l ((Finset.mem_filter.1 h1).2.2 x' (Finset.mem_filter.1 h2).1)
    · exact (Finset.mem_filter.1 h1).2.1 x' (Finset.mem_filter.1 h2).1 hx'l
  have hbd : Bd.card ≤ E.card * E.card := by
    have h1 : Bd ⊆ E.sigma fun e => (X e).filter fun x => ∃ e' ∈ E, e' ≠ e ∧ On e' e x := by
      rintro ⟨e, x⟩ h
      obtain ⟨h, hb⟩ := Finset.mem_filter.1 h
      obtain ⟨he, hx⟩ := Finset.mem_sigma.1 h
      exact Finset.mem_sigma.2 ⟨he, Finset.mem_filter.2 ⟨hx, hb⟩⟩
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_sigma]
    calc ∑ e ∈ E, ((X e).filter fun x => ∃ e' ∈ E, e' ≠ e ∧ On e' e x).card
        ≤ ∑ e ∈ E, E.card := Finset.sum_le_sum fun e he => by
          refine card_le_of_rel (fun x e' => e' ∈ E ∧ e' ≠ e ∧ On e' e x) ?_ ?_
          · intro x hx
            obtain ⟨-, e', he', h1, h2⟩ := Finset.mem_filter.1 hx
            exact ⟨e', he', he', h1, h2⟩
          · rintro x hx x' hx' e' ⟨he', h1, h2⟩ ⟨-, -, h3⟩
            have hxx := (Finset.mem_filter.1 hx).1
            have hxx' := (Finset.mem_filter.1 hx').1
            have hee' : e.1 ≠ e'.1 :=
              hP.ne (mem_offAv.1 he).1 (mem_offAv.1 he').1 (Ne.symm h1)
            have f1 : ln e x = ln e e' := eq_ln hee' (ht_ln_left e x) h2
            have f2 : ln e x' = ln e e' := eq_ln hee' (ht_ln_left e x') h3
            have hl : On x e x' := by
              unfold On; rw [f2, ← f1]; exact ht_ln_right (hex e he x hxx)
            exact uX e he x' hxx' x hxx hl
      _ = E.card * E.card := by rw [Finset.sum_const, smul_eq_mul]
  have := Finset.sum_congr rfl fun e (_ : e ∈ E) => hXcard e
  omega

open Classical in
private theorem A_partition (A D : Finset Pt) (e : Pt) :
    (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a).card +
      (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∀ d ∈ D, ¬ On d e a).card +
      (A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∃ d ∈ D, On d e a).card +
      (A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∀ d ∈ D, ¬ On d e a).card = A.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun a => ∀ b ∈ A, On b e a → b = a)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := A.filter fun a => ∀ b ∈ A, On b e a → b = a) (fun a => ∃ d ∈ D, On d e a)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := A.filter fun a => ¬ ∀ b ∈ A, On b e a → b = a) (fun a => ∃ d ∈ D, On d e a)
  simp only [Finset.filter_filter] at h2 h3
  have e1 : (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ¬ ∃ d ∈ D, On d e a) =
      A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∀ d ∈ D, ¬ On d e a := by
    ext a; simp only [Finset.mem_filter, not_exists, not_and]
  have e2 : (A.filter fun a => (¬ ∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a) =
      A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∃ d ∈ D, On d e a := by
    ext a; simp only [Finset.mem_filter, not_forall]
    constructor
    · rintro ⟨h, ⟨b, hb, hbl, hba⟩, hd⟩; exact ⟨h, ⟨b, hb, hba, hbl⟩, hd⟩
    · rintro ⟨h, ⟨b, hb, hba, hbl⟩, hd⟩; exact ⟨h, ⟨b, hb, hbl, hba⟩, hd⟩
  have e3 : (A.filter fun a => (¬ ∀ b ∈ A, On b e a → b = a) ∧ ¬ ∃ d ∈ D, On d e a) =
      A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∀ d ∈ D, ¬ On d e a := by
    ext a; simp only [Finset.mem_filter, not_forall, not_exists, not_and]
    constructor
    · rintro ⟨h, ⟨b, hb, hbl, hba⟩, hd⟩; exact ⟨h, ⟨b, hb, hba, hbl⟩, hd⟩
    · rintro ⟨h, ⟨b, hb, hba, hbl⟩, hd⟩; exact ⟨h, ⟨b, hb, hbl, hba⟩, hd⟩
  rw [e1] at h2
  rw [e2, e3] at h3
  omega

open Classical in
private theorem D_partition (A D : Finset Pt) (e : Pt) :
    (D.filter fun d => ∀ b ∈ A, ¬ On b e d).card + (D.filter fun d => ∃ a ∈ A, On a e d).card =
      D.card := by
  have := Finset.card_filter_add_card_filter_not (s := D) (fun d => ∃ a ∈ A, On a e d)
  have e1 : (D.filter fun d => ¬ ∃ a ∈ A, On a e d) = D.filter fun d => ∀ b ∈ A, ¬ On b e d := by
    ext d; simp only [Finset.mem_filter, not_exists, not_and]
  rw [e1] at this
  omega

open Classical in
/-- Lower bound for the singles: the tangent singles of the points of `T`, and the singles through
the points off `A` and `v`. -/
private theorem card_sing_ge {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P) {v : Pt}
    (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) {T : Finset Pt} (hTA : T ⊆ A) {tn : Pt → Pt}
    (htn : ∀ a ∈ T, (a, tn a) ∈ sing A (ptsOn P v))
    (htnE : ∀ e ∈ offAv P A v, (T.filter fun a => On e a (tn a)).card ≤ 2) :
    T.card + ∑ e ∈ offAv P A v,
      (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ ptsOn P v, On d e a).card ≤
      (sing A (ptsOn P v)).card + 4 * (offAv P A v).card +
        (offAv P A v).card * (offAv P A v).card := by
  set D := ptsOn P v
  set E := offAv P A v
  set A1 : Pt → Finset Pt := fun e =>
    A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have hea : ∀ e ∈ E, ∀ a ∈ A, e.1 ≠ a.1 := fun e he a ha =>
    hP.ne (mem_offAv.1 he).1 (hAP ha) fun h => (mem_offAv.1 he).2.1 (h ▸ ha)
  have had : ∀ a ∈ A, ∀ d ∈ D, a.1 ≠ d.1 := fun a ha d hd =>
    hP.ne (hAP ha) (hmD d hd).1 fun h => hAv a ha (h ▸ (hmD d hd).2)
  set T1 := T.filter fun a => ∀ e ∈ E, ¬ On e a (tn a)
  set S := E.sigma A1
  set S1 := S.filter fun i => (∀ e' ∈ E, e' ≠ i.1 → ¬ On e' i.1 i.2) ∧
    ¬ (i.2 ∈ T ∧ On i.1 i.2 (tn i.2))
  -- the map into the singles
  have hinj : (T1.disjSum S1).card ≤ (sing A D).card := by
    refine card_le_of_rel (fun x y => Sum.elim (fun a => y = (a, tn a))
      (fun i => y.1 = i.2 ∧ y.2 ∈ D ∧ On y.2 i.1 i.2) x) ?_ ?_
    · intro x hx
      rw [Finset.mem_disjSum] at hx
      rcases hx with ⟨a, ha, rfl⟩ | ⟨⟨e, a⟩, hi, rfl⟩
      · exact ⟨(a, tn a), htn a (Finset.mem_filter.1 ha).1, rfl⟩
      · obtain ⟨hi, -⟩ := Finset.mem_filter.1 hi
        obtain ⟨he, ha⟩ := Finset.mem_sigma.1 hi
        obtain ⟨haA, hsg, d, hd, hdl⟩ := Finset.mem_filter.1 ha
        simp only at he haA hsg hd hdl
        have hed := hea e he a haA
        have e1 : ln e a = ln a d := eq_ln (had a haA d hd) (ht_ln_right hed) hdl
        refine ⟨(a, d), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨haA, hd⟩, fun b hb hbl =>
          hsg b hb (by unfold On at hbl ⊢; rw [e1]; exact hbl)⟩, rfl, hd, hdl⟩
    · intro x hx x' hx' y h1 h2
      rw [Finset.mem_disjSum] at hx hx'
      rcases hx with ⟨a, ha, rfl⟩ | ⟨⟨e, a⟩, hi, rfl⟩ <;>
        rcases hx' with ⟨a', ha', rfl⟩ | ⟨⟨e', a'⟩, hi', rfl⟩ <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      · have := congrArg Prod.fst (h1.symm.trans h2)
        simp only at this
        rw [this]
      · exfalso
        obtain ⟨hi', hno', -⟩ := Finset.mem_filter.1 hi'
        obtain ⟨he', ha'A⟩ := Finset.mem_sigma.1 hi'
        simp only at he' ha'A hno'
        rw [h1] at h2
        obtain ⟨h21, -, h23⟩ := h2
        simp only at h21 h23
        subst h21
        have haA := hTA (Finset.mem_filter.1 ha).1
        have e1 : ln e' a = ln a (tn a) :=
          eq_ln (had a haA (tn a) (Finset.mem_product.1 (Finset.mem_filter.1
            (htn a (Finset.mem_filter.1 ha).1)).1).2) (ht_ln_right (hea e' he' a haA)) h23
        exact (Finset.mem_filter.1 ha).2 e' he' (by unfold On; rw [← e1]; exact ht_ln_left _ _)
      · exfalso
        obtain ⟨hi, hno, -⟩ := Finset.mem_filter.1 hi
        obtain ⟨he, haA⟩ := Finset.mem_sigma.1 hi
        simp only at he haA hno
        rw [h2] at h1
        obtain ⟨h11, -, h13⟩ := h1
        simp only at h11 h13
        subst h11
        have ha'A := hTA (Finset.mem_filter.1 ha').1
        have e1 : ln e a' = ln a' (tn a') :=
          eq_ln (had a' ha'A (tn a') (Finset.mem_product.1 (Finset.mem_filter.1
            (htn a' (Finset.mem_filter.1 ha').1)).1).2) (ht_ln_right (hea e he a' ha'A)) h13
        exact (Finset.mem_filter.1 ha').2 e he (by unfold On; rw [← e1]; exact ht_ln_left _ _)
      · obtain ⟨hi, hno, -⟩ := Finset.mem_filter.1 hi
        obtain ⟨he, haA⟩ := Finset.mem_sigma.1 hi
        obtain ⟨hi', -, -⟩ := Finset.mem_filter.1 hi'
        obtain ⟨he', -⟩ := Finset.mem_sigma.1 hi'
        simp only at he haA hno he'
        obtain ⟨h11, h12, h13⟩ := h1
        obtain ⟨h21, -, h23⟩ := h2
        have haa : a' = a := h21.symm.trans h11
        subst haa
        have hA' := (Finset.mem_filter.1 haA).1
        have e1 : ln e a' = ln a' y.2 := eq_ln (had a' hA' y.2 h12)
          (ht_ln_right (hea e he a' hA')) h13
        have e2 : ln e' a' = ln a' y.2 :=
          eq_ln (had a' hA' y.2 h12) (ht_ln_right (hea e' he' a' hA')) h23
        by_contra hne
        have hee : e' ≠ e := fun h => hne (by rw [h])
        exact hno e' he' hee (by unfold On; rw [e1, ← e2]; exact ht_ln_left _ _)
  -- the removed parts
  have hT : T.card ≤ T1.card + 2 * E.card := by
    have hsub : T ⊆ T1 ∪ E.biUnion fun e => T.filter fun a => On e a (tn a) := by
      intro a ha
      by_cases h : ∀ e ∈ E, ¬ On e a (tn a)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
      · push Not at h
        obtain ⟨e, he, hel⟩ := h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨ha, hel⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (E.biUnion fun e => T.filter fun a => On e a (tn a)).card ≤ 2 * E.card := by
      refine (Finset.card_biUnion_le).trans ?_
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum htnE
    omega
  have hS : S.card ≤ S1.card + E.card * E.card + 2 * E.card := by
    set R1 := S.filter fun i => ∃ e' ∈ E, e' ≠ i.1 ∧ On e' i.1 i.2
    set R2 := S.filter fun i => i.2 ∈ T ∧ On i.1 i.2 (tn i.2)
    have hsub : S ⊆ S1 ∪ R1 ∪ R2 := by
      intro i hi
      by_cases h1 : ∃ e' ∈ E, e' ≠ i.1 ∧ On e' i.1 i.2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h1⟩))
      by_cases h2 : i.2 ∈ T ∧ On i.1 i.2 (tn i.2)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h2⟩)
      push Not at h1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨hi, fun e' he' hne => h1 e' he' hne, fun h => h2 h⟩))
    have hR1 : R1.card ≤ E.card * E.card := by
      have h1 : R1 ⊆ E.sigma fun e => (A1 e).filter fun a => ∃ e' ∈ E, e' ≠ e ∧ On e' e a := by
        rintro ⟨e, a⟩ h
        obtain ⟨h, hb⟩ := Finset.mem_filter.1 h
        obtain ⟨he, ha⟩ := Finset.mem_sigma.1 h
        exact Finset.mem_sigma.2 ⟨he, Finset.mem_filter.2 ⟨ha, hb⟩⟩
      refine (Finset.card_le_card h1).trans ?_
      rw [Finset.card_sigma]
      calc ∑ e ∈ E, ((A1 e).filter fun a => ∃ e' ∈ E, e' ≠ e ∧ On e' e a).card
          ≤ ∑ e ∈ E, E.card := Finset.sum_le_sum fun e he => by
            refine card_le_of_rel (fun a e' => e' ∈ E ∧ e' ≠ e ∧ On e' e a) ?_ ?_
            · intro a ha
              obtain ⟨-, e', he', h1, h2⟩ := Finset.mem_filter.1 ha
              exact ⟨e', he', he', h1, h2⟩
            · rintro a ha a' ha' e' ⟨he', h1, h2⟩ ⟨-, -, h3⟩
              have haA := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
              have hsg' := (Finset.mem_filter.1 (Finset.mem_filter.1 ha').1).2.1
              have hee' : e.1 ≠ e'.1 :=
                hP.ne (mem_offAv.1 he).1 (mem_offAv.1 he').1 (Ne.symm h1)
              have f1 : ln e a = ln e e' := eq_ln hee' (ht_ln_left e a) h2
              have f2 : ln e a' = ln e e' := eq_ln hee' (ht_ln_left e a') h3
              exact hsg' a haA (by unfold On; rw [f2, ← f1]; exact ht_ln_right (hea e he a haA))
        _ = E.card * E.card := by rw [Finset.sum_const, smul_eq_mul]
    have hR2 : R2.card ≤ 2 * E.card := by
      have h1 : R2 ⊆ E.sigma fun e => T.filter fun a => On e a (tn a) := by
        rintro ⟨e, a⟩ h
        obtain ⟨h, ha, hl⟩ := Finset.mem_filter.1 h
        obtain ⟨he, -⟩ := Finset.mem_sigma.1 h
        exact Finset.mem_sigma.2 ⟨he, Finset.mem_filter.2 ⟨ha, hl⟩⟩
      refine (Finset.card_le_card h1).trans ?_
      rw [Finset.card_sigma, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum htnE
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hSc : S.card = ∑ e ∈ E, (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧
      ∃ d ∈ D, On d e a).card := Finset.card_sigma _ _
  rw [Finset.card_disjSum] at hinj
  omega

open Classical in
private theorem card_O123 {P A : Finset Pt} {v : Pt} (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    (O1 P A v).card + (O2 P A).card + (O3 P A v).card ≤ (ordl P).card := by
  have d12 : Disjoint (O1 P A v) (O2 P A) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨-, a, ha, d, hd, hp⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, b, hb, b', hb', hbb, hp'⟩ := Finset.mem_filter.1 h2
    have : d ∈ ({b, b'} : Finset Pt) := by rw [← hp', hp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hAv d hb (mem_ptsOn.1 hd).2
    · exact hAv d hb' (mem_ptsOn.1 hd).2
  have d3 : Disjoint (O1 P A v ∪ O2 P A) (O3 P A v) := by
    rw [Finset.disjoint_left]
    intro w h1 h3
    obtain ⟨hw, e, he, hel⟩ := Finset.mem_filter.1 h3
    obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
    have hep : e ∈ ptsOn P w := mem_ptsOn.2 ⟨heP, hel⟩
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨-, a, ha, d, hd, hp⟩ := Finset.mem_filter.1 h1
      rw [hp] at hep
      simp only [Finset.mem_insert, Finset.mem_singleton] at hep
      rcases hep with rfl | rfl
      · exact heA ha
      · exact hev (mem_ptsOn.1 hd).2
    · obtain ⟨-, b, hb, b', hb', -, hp⟩ := Finset.mem_filter.1 h1
      rw [hp] at hep
      simp only [Finset.mem_insert, Finset.mem_singleton] at hep
      rcases hep with rfl | rfl
      · exact heA hb
      · exact heA hb'
  have hsub : O1 P A v ∪ O2 P A ∪ O3 P A v ⊆ ordl P := by
    intro w hw
    simp only [Finset.mem_union] at hw
    rcases hw with (h | h) | h <;> exact (Finset.mem_filter.1 h).1
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d12] at this
  exact this

open Classical in
/-- The bookkeeping inequality for a conic set `A` off a line `v`, with tangent singles on `T`. -/
private theorem bc1 {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P) (hA2 : ∀ w, (ptsOn A w).card ≤ 2)
    {v : Pt} (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) {T : Finset Pt} (hTA : T ⊆ A) {tn : Pt → Pt}
    (htn : ∀ a ∈ T, (a, tn a) ∈ sing A (ptsOn P v))
    (htnE : ∀ e ∈ offAv P A v, (T.filter fun a => On e a (tn a)).card ≤ 2) :
    3 * T.card + A.card * A.card + 2 * ((offAv P A v).card * (ptsOn P v).card) ≤
      2 * (ordl P).card + A.card + A.card * (ptsOn P v).card +
        (offAv P A v).card * A.card + 12 * (offAv P A v).card +
          5 * ((offAv P A v).card * (offAv P A v).card) := by
  set D := ptsOn P v
  set E := offAv P A v
  have hDv : ∀ d ∈ D, ht d v.1 = v.2 := fun d hd => (mem_ptsOn.1 hd).2
  have hG : Gen (A ∪ D) := hP.subset (Finset.union_subset hAP (Finset.filter_subset _ _))
  set a1 : Pt → ℕ := fun e =>
    (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a).card
  set a2 : Pt → ℕ := fun e =>
    (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∀ d ∈ D, ¬ On d e a).card
  set a3 : Pt → ℕ := fun e =>
    (A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∃ d ∈ D, On d e a).card
  set a4 : Pt → ℕ := fun e =>
    (A.filter fun a => (∃ b ∈ A, b ≠ a ∧ On b e a) ∧ ∀ d ∈ D, ¬ On d e a).card
  set d0 : Pt → ℕ := fun e => (D.filter fun d => ∀ b ∈ A, ¬ On b e d).card
  set dm : Pt → ℕ := fun e => (D.filter fun d => ∃ a ∈ A, On a e d).card
  have f1 : (sing A D).card + A.card * (A.card - 1) = A.card * D.card + (free A D).card :=
    sum_singles_free hA2 hG hDv hAv
  have f2 : (sing A D).card ≤ (O1 P A v).card + ∑ e ∈ E, a1 e := card_sing_le hP hAP hAv
  have f3 : (free A D).card ≤ 2 * (O2 P A).card + ∑ e ∈ E, a4 e := card_free_le hP hAP hA2
  have f4 : ∑ e ∈ E, (d0 e + a2 e) ≤ (O3 P A v).card + E.card * E.card := card_O3_ge hP hAP hAv
  have f5 : T.card + ∑ e ∈ E, a1 e ≤ (sing A D).card + 4 * E.card + E.card * E.card :=
    card_sing_ge hP hAP hAv hTA htn htnE
  have f6 : (O1 P A v).card + (O2 P A).card + (O3 P A v).card ≤ (ordl P).card := card_O123 hAv
  have f7 : ∑ e ∈ E, 2 * dm e ≤ ∑ e ∈ E, (2 * a1 e + a3 e) :=
    Finset.sum_le_sum fun e he => two_Dm_le hP hAP hA2 (mem_offAv.1 he).1 (mem_offAv.1 he).2.1
      (mem_offAv.1 he).2.2
  have f8 : ∑ e ∈ E, (a1 e + a2 e + a3 e + a4 e) = ∑ e ∈ E, A.card :=
    Finset.sum_congr rfl fun e _ => A_partition A D e
  have f9 : ∑ e ∈ E, (d0 e + dm e) = ∑ e ∈ E, D.card :=
    Finset.sum_congr rfl fun e _ => D_partition A D e
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at f4 f7 f8 f9
  have hαα : A.card * (A.card - 1) + A.card = A.card * A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [h]
    · obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
      rw [hm]; simp; ring
  set s1 := ∑ e ∈ E, a1 e
  set s2 := ∑ e ∈ E, a2 e
  set s3 := ∑ e ∈ E, a3 e
  set s4 := ∑ e ∈ E, a4 e
  set s5 := ∑ e ∈ E, d0 e
  set s6 := ∑ e ∈ E, dm e
  nlinarith

/-!
## Tangent singles of a conic set
-/

private theorem ln_xpt {c : Fin 10 → ℝ} {p : Pt} (hN : Nice c p) : ln p (xpt c p) = tline c p := by
  have hx : p.1 ≠ (xpt c p).1 := by
    intro h
    have := hN.tpar_ne
    simp only [xpt] at h
    exact this (by linarith)
  exact (eq_ln hx (on_tline c p) (xpt_on_tline c p)).symm

/-- The tangent at a nice point `p` of a conic set, when its second point lies on the line, is a
single. -/
private theorem tangent_single {P A : Finset Pt} {q : Fin 6 → ℝ}
    (hqA : ∀ a ∈ A, quad q a = 0) {v p : Pt}
    (hN : Nice (qlCub q v) p) (hpA : p ∈ A) (hXD : xpt (qlCub q v) p ∈ ptsOn P v) :
    (p, xpt (qlCub q v) p) ∈ sing A (ptsOn P v) := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpA, hXD⟩, fun b hb hbl => ?_⟩
  simp only at hbl ⊢
  unfold On at hbl
  rw [ln_xpt hN] at hbl
  have hcb : cub (qlCub q v) b = 0 := by rw [cub_qlCub, hqA b hb, zero_mul]
  rcases hN.on_tline hcb hbl with h | h
  · exact h
  · exact absurd (h ▸ hqA b hb) (xpt_off_conic hN (hqA p hpA))

open Classical in
/-- A point off the conic lies on at most two tangents at nice points. -/
private theorem card_tangents_through {A : Finset Pt} (hG : Gen A) (hA : ∀ w, (ptsOn A w).card ≤ 2)
    {q : Fin 6 → ℝ} (hqA : ∀ a ∈ A, quad q a = 0) {v e : Pt} (he : quad q e ≠ 0)
    {T : Finset Pt} (hTA : T ⊆ A) (hTN : ∀ p ∈ T, Nice (qlCub q v) p)
    (hAv : ∀ a ∈ A, lnf v a ≠ 0) :
    (T.filter fun p => On e p (xpt (qlCub q v) p)).card ≤ 2 := by
  refine card_conic_polar (v := v) hG hA hqA he (fun x hx => hTA
    (Finset.mem_filter.1 hx).1) fun s hs => ?_
  obtain ⟨hsT, hsl⟩ := Finset.mem_filter.1 hs
  refine ⟨(hTN s hsT).2.1, hAv s (hTA hsT), ?_⟩
  unfold On at hsl
  rw [ln_xpt (hTN s hsT)] at hsl
  exact hsl

private theorem Tri.swap {P : Finset Pt} (hP : Gen P) {p x y : Pt} (h : Tri P p x y) :
    Tri P p y x := by
  obtain ⟨hp, hx, hy, hxp, hyp, hxy, hl, hm⟩ := h
  have hpx := hP.ne hp hx (Ne.symm hxp)
  have hpy := hP.ne hp hy (Ne.symm hyp)
  have e : ln p x = ln p y := eq_ln hpy (ht_ln_left p x) hl
  refine ⟨hp, hy, hx, hyp, hxp, Ne.symm hxy, ?_, fun z hz hzl => ?_⟩
  · rw [← e]; exact ht_ln_right hpx
  · rw [← e] at hzl
    rcases hm z hz hzl with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

open Classical in
private theorem card_sing_eq_sum {A D : Finset Pt} :
    (sing A D).card = ∑ a ∈ A, (D.filter fun d => ∀ b ∈ A, On b a d → b = a).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    exact Finset.mem_sigma.2 ⟨h1, Finset.mem_filter.2 ⟨h2, h⟩⟩
  · intro x _ y _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨a, d⟩ h
    obtain ⟨ha, hd⟩ := Finset.mem_sigma.1 h
    obtain ⟨hd, h⟩ := Finset.mem_filter.1 hd
    exact ⟨(a, d), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hd⟩, h⟩, rfl⟩

open Classical in
/-- The total of `badA` over `A` is bounded by the ordinary lines and the spoilers. -/
private theorem sum_badA_le {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA2 : ∀ w, (ptsOn A w).card ≤ 2)
    {v : Pt} (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    ∑ a ∈ A, badA P A v a ≤ (ordl P).card + 2 * ((offAv P A v).card * A.card) := by
  set D := ptsOn P v
  set E := offAv P A v
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have had : ∀ a ∈ A, ∀ d ∈ D, a.1 ≠ d.1 := fun a ha d hd =>
    hP.ne (hAP ha) (hmD d hd).1 fun h => hAv a ha (h ▸ (hmD d hd).2)
  have per : ∀ a ∈ A, badA P A v a ≤ (D.filter fun d => ∀ b ∈ A, On b a d → b = a).card +
      E.card := by
    intro a ha
    have hsub : (D.filter fun d => ¬ ∃ a', a' ∈ A ∧ Tri P a d a') ⊆
        (D.filter fun d => ∀ b ∈ A, On b a d → b = a) ∪
          D.filter fun d => ∃ e ∈ E, On e a d := by
      intro d hd
      obtain ⟨hdD, hno⟩ := Finset.mem_filter.1 hd
      by_cases hs : ∀ b ∈ A, On b a d → b = a
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hdD, hs⟩)
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hdD, ?_⟩)
      push Not at hs
      obtain ⟨b, hb, hbl, hba⟩ := hs
      by_contra hE
      push Not at hE
      refine hno ⟨b, hb, hAP ha, (hmD d hdD).1, hAP hb, fun h => had a ha d hdD (h ▸ rfl), hba,
        fun h => had b hb d hdD (h ▸ rfl) |>.elim, hbl, fun z hz hzl => ?_⟩
      by_cases hzA : z ∈ A
      · by_cases hza : z = a
        · exact Or.inl hza
        · right; right
          by_contra hzb
          have hsub : ({a, b, z} : Finset Pt) ⊆ ptsOn A (ln a d) := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · rw [h]; exact mem_ptsOn.2 ⟨ha, ht_ln_left _ _⟩
            · rw [h]; exact mem_ptsOn.2 ⟨hb, hbl⟩
            · rw [h]; exact mem_ptsOn.2 ⟨hzA, hzl⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_eq_three.2 ⟨a, b, z, Ne.symm hba, Ne.symm hza, Ne.symm hzb, rfl⟩] at h1
          have := hA2 (ln a d)
          omega
      by_cases hzv : ht z v.1 = v.2
      · right; left
        by_contra hzd
        have e1 := eq_ln (hP.ne hz (hmD d hdD).1 hzd) hzv (hmD d hdD).2
        have e2 := eq_ln (hP.ne hz (hmD d hdD).1 hzd) hzl (ht_ln_right (had a ha d hdD))
        exact hAv a ha (by rw [e1, ← e2]; exact ht_ln_left a d)
      · exact absurd hzl (hE z (mem_offAv.2 ⟨hz, hzA, hzv⟩))
    have h2 : (D.filter fun d => ∃ e ∈ E, On e a d).card ≤ E.card := by
      refine card_le_of_rel (fun d e => e ∈ E ∧ On e a d) ?_ ?_
      · intro d hd
        obtain ⟨-, e, he, hel⟩ := Finset.mem_filter.1 hd
        exact ⟨e, he, he, hel⟩
      · rintro d hd d' hd' e ⟨he, h1⟩ ⟨-, h2⟩
        have hdD := (Finset.mem_filter.1 hd).1
        have hdD' := (Finset.mem_filter.1 hd').1
        obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
        have hae : a.1 ≠ e.1 := hP.ne (hAP ha) heP fun h => heA (h ▸ ha)
        have e1 : ln a d = ln a e := eq_ln hae (ht_ln_left a d) h1
        have e2 : ln a d' = ln a e := eq_ln hae (ht_ln_left a d') h2
        by_contra hdd
        have f1 := eq_ln (hP.ne (hmD d hdD).1 (hmD d' hdD').1 hdd) (hmD d hdD).2 (hmD d' hdD').2
        have f2 := eq_ln (hP.ne (hmD d hdD).1 (hmD d' hdD').1 hdd)
          (ht_ln_right (had a ha d hdD)) (by rw [e1, ← e2]; exact ht_ln_right (had a ha d' hdD'))
        exact hAv a ha (by rw [f1, ← f2]; exact ht_ln_left a d)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (D.filter fun d => ¬ ∃ a', a' ∈ A ∧ Tri P a d a').card ≤ _
    omega
  have hsum := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← card_sing_eq_sum] at hsum
  have h3 := card_sing_le hP hAP hAv
  have h4 : (O1 P A v).card ≤ (ordl P).card := Finset.card_le_card (Finset.filter_subset _ _)
  have h5 : ∑ e ∈ E, (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a).card ≤
      E.card * A.card := by
    calc _ ≤ ∑ e ∈ E, A.card := Finset.sum_le_sum fun e _ => Finset.card_le_card
          (Finset.filter_subset _ _)
      _ = E.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  have h6 : ∑ a ∈ A, badA P A v a ≤ (sing A D).card + A.card * E.card := hsum
  nlinarith

open Classical in
private theorem card_sing_eq_sum' {A D : Finset Pt} :
    (sing A D).card = ∑ d ∈ D, (A.filter fun a => ∀ b ∈ A, On b a d → b = a).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    exact Finset.mem_sigma.2 ⟨h2, Finset.mem_filter.2 ⟨h1, h⟩⟩
  · intro x _ y _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨d, a⟩ h
    obtain ⟨hd, ha⟩ := Finset.mem_sigma.1 h
    obtain ⟨ha, h⟩ := Finset.mem_filter.1 ha
    exact ⟨(a, d), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hd⟩, h⟩, rfl⟩

open Classical in
/-- The total of `badD` over the points of the line. -/
private theorem sum_badD_le {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA2 : ∀ w, (ptsOn A w).card ≤ 2)
    {v : Pt} (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    ∑ d ∈ ptsOn P v, badD P A d ≤ (ordl P).card + (offAv P A v).card * A.card +
      2 * ((offAv P A v).card * (ptsOn P v).card) := by
  set D := ptsOn P v
  set E := offAv P A v
  have hmD : ∀ d ∈ D, d ∈ P ∧ ht d v.1 = v.2 := fun d hd => mem_ptsOn.1 hd
  have had : ∀ a ∈ A, ∀ d ∈ D, a.1 ≠ d.1 := fun a ha d hd =>
    hP.ne (hAP ha) (hmD d hd).1 fun h => hAv a ha (h ▸ (hmD d hd).2)
  have per : ∀ d ∈ D, badD P A d ≤ (A.filter fun a => ∀ b ∈ A, On b a d → b = a).card +
      2 * E.card := by
    intro d hd
    have hdP := (hmD d hd).1
    have hsub : (A.filter fun a => ¬ ∃ a', a' ∈ A ∧ Tri P d a a') ⊆
        (A.filter fun a => ∀ b ∈ A, On b a d → b = a) ∪
          A.filter fun a => ∃ e ∈ E, On e d a := by
      intro a ha
      obtain ⟨haA, hno⟩ := Finset.mem_filter.1 ha
      have hda := had a haA d hd
      have elc : ln d a = ln a d := ln_comm hda.symm
      by_cases hs : ∀ b ∈ A, On b a d → b = a
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨haA, hs⟩)
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨haA, ?_⟩)
      push Not at hs
      obtain ⟨b, hb, hbl, hba⟩ := hs
      by_contra hE
      push Not at hE
      have hbl' : ht b (ln d a).1 = (ln d a).2 := by rw [elc]; exact hbl
      refine hno ⟨b, hb, hdP, hAP haA, hAP hb, fun h => had a haA d hd (h ▸ rfl),
        fun h => had b hb d hd (h ▸ rfl), Ne.symm hba, hbl', fun z hz hzl => ?_⟩
      rw [elc] at hzl
      by_cases hzA : z ∈ A
      · by_cases hza : z = a
        · exact Or.inr (Or.inl hza)
        · right; right
          by_contra hzb
          have hsub : ({a, b, z} : Finset Pt) ⊆ ptsOn A (ln a d) := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · rw [h]; exact mem_ptsOn.2 ⟨haA, ht_ln_left _ _⟩
            · rw [h]; exact mem_ptsOn.2 ⟨hb, hbl⟩
            · rw [h]; exact mem_ptsOn.2 ⟨hzA, hzl⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_eq_three.2 ⟨a, b, z, Ne.symm hba, Ne.symm hza, Ne.symm hzb, rfl⟩] at h1
          have := hA2 (ln a d)
          omega
      by_cases hzv : ht z v.1 = v.2
      · left
        by_contra hzd
        have e1 := eq_ln (hP.ne hz hdP hzd) hzv (hmD d hd).2
        have e2 := eq_ln (hP.ne hz hdP hzd) hzl (ht_ln_right hda)
        exact hAv a haA (by rw [e1, ← e2]; exact ht_ln_left a d)
      · exact absurd (by rw [← elc] at hzl; exact hzl) (hE z (mem_offAv.2 ⟨hz, hzA, hzv⟩))
    have h2 : (A.filter fun a => ∃ e ∈ E, On e d a).card ≤ 2 * E.card := by
      have hsub : (A.filter fun a => ∃ e ∈ E, On e d a) ⊆
          E.biUnion fun e => ptsOn A (ln d e) := by
        intro a ha
        obtain ⟨haA, e, he, hel⟩ := Finset.mem_filter.1 ha
        obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
        have hde : d.1 ≠ e.1 := hP.ne hdP heP fun h => hev (h ▸ (hmD d hd).2)
        have e1 : ln d a = ln d e := eq_ln hde (ht_ln_left d a) hel
        refine Finset.mem_biUnion.2 ⟨e, he, mem_ptsOn.2 ⟨haA, ?_⟩⟩
        rw [← e1]; exact ht_ln_right (had a haA d hd).symm
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun e _ => hA2 _
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (A.filter fun a => ¬ ∃ a', a' ∈ A ∧ Tri P d a a').card ≤ _
    omega
  have hsum := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← card_sing_eq_sum'] at hsum
  have h3 := card_sing_le hP hAP hAv
  have h4 : (O1 P A v).card ≤ (ordl P).card := Finset.card_le_card (Finset.filter_subset _ _)
  have h5 : ∑ e ∈ E, (A.filter fun a => (∀ b ∈ A, On b e a → b = a) ∧ ∃ d ∈ D, On d e a).card ≤
      E.card * A.card := by
    calc _ ≤ ∑ e ∈ E, A.card := Finset.sum_le_sum fun e _ => Finset.card_le_card
          (Finset.filter_subset _ _)
      _ = E.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  have h6 : ∑ d ∈ D, badD P A d ≤ (sing A D).card + D.card * (2 * E.card) := hsum
  nlinarith

/-- A union of finite sets meeting pairwise in at most one element. -/
private theorem sum_card_le_biUnion {α β : Type*} [DecidableEq β] (S : Finset α)
    (L : α → Finset β) (hL : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (L x ∩ L y).card ≤ 1) :
    ∑ x ∈ S, (L x).card ≤ (S.biUnion L).card + S.card * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ih' := ih fun x hx y hy hxy => hL x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have h1 := Finset.card_union_add_card_inter (L a) (S.biUnion L)
    have h2 : (L a ∩ S.biUnion L).card ≤ S.card := by
      rw [Finset.inter_biUnion]
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ x ∈ S, (L a ∩ L x).card ≤ ∑ x ∈ S, 1 := Finset.sum_le_sum fun x hx =>
            hL a (Finset.mem_insert_self a S) x (Finset.mem_insert_of_mem hx)
              fun h => ha (h ▸ hx)
        _ = S.card := by simp
    nlinarith

open Classical in
/-- At a nice point whose second tangent point is off the set and with few bad lines, many
ordinary chords pass through the second tangent point. -/
private theorem chords_for_point {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA2 : ∀ w, (ptsOn A w).card ≤ 2) {q : Fin 6 → ℝ} (hq0 : q ≠ 0)
    (hqA : ∀ a ∈ A, quad q a = 0) (hcard : 6 ≤ A.card) {v : Pt}
    (hAv : ∀ a ∈ A, lnf v a ≠ 0) {K1 K2 : ℕ}
    (hK1 : (A.filter fun a => (ptsOn P v).card ≤ 8 * badA P A v a).card ≤ K1)
    (hK2 : ((ptsOn P v).filter fun d => (ptsOn P v).card ≤ 8 * badD P A d).card ≤ K2)
    (hbig : 8 * (K1 + K2) < 7 * (ptsOn P v).card) {p : Pt} (hN : Nice (qlCub q v) p)
    (hpA : p ∈ A) (hX : xpt (qlCub q v) p ∉ P) (hbp : 8 * badA P A v p < (ptsOn P v).card) :
    5 * (ptsOn P v).card < 16 * ((ordl P).filter fun w =>
      ht (xpt (qlCub q v) p) w.1 = w.2).card + 40 + 16 * (offAv P A v).card := by
  set D := ptsOn P v
  set Cand := D.filter fun d => ∃ a', a' ∈ A ∧ Tri P p d a'
  have hCand : Cand.card + badA P A v p = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (fun d => ∃ a', a' ∈ A ∧ Tri P p d a')
  set Bd1 := Cand.filter fun d => ∃ a', a' ∈ A ∧ Tri P p d a' ∧ D.card ≤ 8 * badA P A v a'
  set Bd2 := Cand.filter fun d => D.card ≤ 8 * badD P A d
  have hB1 : Bd1.card ≤ K1 := by
    refine le_trans ?_ hK1
    refine card_le_of_rel (fun d a' => Tri P p d a') ?_ ?_
    · intro d hd
      obtain ⟨-, a', ha', T, hb⟩ := Finset.mem_filter.1 hd
      exact ⟨a', Finset.mem_filter.2 ⟨ha', hb⟩, T⟩
    · intro d _ d' _ a' h1 h2
      exact Tri.unique hP h1 h2
  have hB2 : Bd2.card ≤ K2 := le_trans (Finset.card_le_card fun d hd =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1,
      (Finset.mem_filter.1 hd).2⟩) hK2
  have hex : ∃ d ∈ Cand, d ∉ Bd1 ∧ d ∉ Bd2 := by
    by_contra hc
    push Not at hc
    have hsub : Cand ⊆ Bd1 ∪ Bd2 := by
      intro d hd
      by_cases h1 : d ∈ Bd1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hc d hd h1)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨d, hd, hd1, hd2⟩ := hex
  obtain ⟨hdD, a', ha', T⟩ := Finset.mem_filter.1 hd
  have hba' : 8 * badA P A v a' < D.card := by
    by_contra h
    exact hd1 (Finset.mem_filter.2 ⟨hd, a', ha', T, not_lt.1 h⟩)
  have hbd : 8 * badD P A d < D.card := by
    by_contra h
    exact hd2 (Finset.mem_filter.2 ⟨hd, not_lt.1 h⟩)
  have hch : D.card ≤ 2 * ((ordl P).filter fun w => ht (xpt (qlCub q v) p) w.1 = w.2).card +
      badA P A v p + badA P A v a' + badD P A d + 5 + 2 * (offAv P A v).card :=
    card_chords_through hP hAP hA2 hq0 hqA hcard hAv hN hpA hX ha' (mem_ptsOn.1 hdD).2
      (T.swap hP)
  omega

open Classical in
/-- Either few points of the conic set lack a tangent single, or there are many ordinary lines. -/
private theorem bc2 {P A : Finset Pt} (hP : Gen P) (hAP : A ⊆ P)
    (hA2 : ∀ w, (ptsOn A w).card ≤ 2) {q : Fin 6 → ℝ} (hq0 : q ≠ 0)
    (hqA : ∀ a ∈ A, quad q a = 0) (hcard : 6 ≤ A.card) {v : Pt}
    (hAv : ∀ a ∈ A, lnf v a ≠ 0) {K1 K2 : ℕ}
    (hK1 : (A.filter fun a => (ptsOn P v).card ≤ 8 * badA P A v a).card ≤ K1)
    (hK2 : ((ptsOn P v).filter fun d => (ptsOn P v).card ≤ 8 * badD P A d).card ≤ K2)
    (hbig : 8 * (K1 + K2) < 7 * (ptsOn P v).card) :
    (A.filter fun p => ¬ (Nice (qlCub q v) p ∧ xpt (qlCub q v) p ∈ P)).card ≤ 12 + K1 ∨
      25 * (ptsOn P v).card < 16 * (ordl P).card + 600 + 80 * (offAv P A v).card := by
  set c := qlCub q v
  set D := ptsOn P v
  have hGA : Gen A := hP.subset hAP
  set N1 := A.filter fun p => Nice c p ∧ xpt c p ∉ P ∧ 8 * badA P A v p < D.card
  set Xs := N1.image (xpt c)
  have hN1 : N1.card ≤ 2 * Xs.card := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := N1) (t := Xs) (f := xpt c)
      (fun p hp => Finset.mem_image_of_mem _ hp) 2 fun X hX => by
        obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hX
        have hp0' := Finset.mem_filter.1 hp0
        refine le_trans (Finset.card_le_card fun p hp => ?_) (card_tangents_through (v := v)
          (e := xpt c p0) hGA hA2 hqA (xpt_off_conic hp0'.2.1 (hqA p0 hp0'.1))
          (T := N1) (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.1 hp).2.1) hAv)
        obtain ⟨hp, hpX⟩ := Finset.mem_filter.1 hp
        refine Finset.mem_filter.2 ⟨hp, ?_⟩
        rw [← hpX]; unfold On; exact ht_ln_right (by
          have h := (Finset.mem_filter.1 hp).2.1
          intro e
          have := h.tpar_ne
          simp only [xpt] at e
          exact this (by linarith))
    omega
  by_cases hX5 : 5 ≤ Xs.card
  · right
    obtain ⟨S5, hS5, hS5c⟩ := Finset.exists_subset_card_eq hX5
    set L : Pt → Finset Pt := fun X => (ordl P).filter fun w => ht X w.1 = w.2
    have hXv : ∀ X ∈ Xs, ht X v.1 = v.2 := fun X hX => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hX
      exact lnf_eq_zero.1 (xpt_on_v (Finset.mem_filter.1 hp).2.1 (hqA p (Finset.mem_filter.1 hp).1))
    have hpair : ∀ X ∈ S5, ∀ Y ∈ S5, X ≠ Y → (L X ∩ L Y).card ≤ 1 := by
      intro X hX Y hY hXY
      refine Finset.card_le_one.2 fun w hw w' hw' => ?_
      obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
      obtain ⟨hw1', hw2'⟩ := Finset.mem_inter.1 hw'
      have hx : X.1 ≠ Y.1 := fun h => hXY (eq_of_line (hXv X (hS5 hX)) (hXv Y (hS5 hY)) h)
      exact (eq_ln hx (Finset.mem_filter.1 hw1).2 (Finset.mem_filter.1 hw2).2).trans
        (eq_ln hx (Finset.mem_filter.1 hw1').2 (Finset.mem_filter.1 hw2').2).symm
    have hsum := sum_card_le_biUnion S5 L hpair
    have hU : (S5.biUnion L).card ≤ (ordl P).card :=
      Finset.card_le_card (Finset.biUnion_subset.2 fun X _ => Finset.filter_subset _ _)
    have hper : ∀ X ∈ S5, 5 * D.card < 16 * (L X).card + 40 + 16 * (offAv P A v).card := by
      intro X hX
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hS5 hX)
      obtain ⟨hpA, hN, hXP, hb⟩ := Finset.mem_filter.1 hp
      exact chords_for_point hP hAP hA2 hq0 hqA hcard hAv hK1 hK2 hbig hN hpA hXP hb
    have h5 : ∑ X ∈ S5, (5 * D.card) < ∑ X ∈ S5, (16 * (L X).card + 40 + 16 * (offAv P A v).card) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by omega)) hper
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      hS5c] at h5
    nlinarith
  · left
    push Not at hX5
    have hnn : (A.filter fun p => ¬ Nice c p) ⊆ (A.filter fun p =>
        q 2 + q 4 * p.1 + 2 * q 5 * p.2 = 0) ∪
          A.filter fun p => gy c p ≠ 0 ∧ tslope c p = v.1 := by
      intro p hp
      obtain ⟨hpA, hn⟩ := Finset.mem_filter.1 hp
      by_cases h1 : q 2 + q 4 * p.1 + 2 * q 5 * p.2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpA, h1⟩)
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpA, ?_, ?_⟩)
      · rw [gy_qlCub, hqA p hpA, add_zero]; exact mul_ne_zero h1 (hAv p hpA)
      · by_contra hm
        exact hn (nice_ql hGA hA2 hq0 hqA hcard hpA (hAv p hpA) h1 hm)
    have h1 := card_vert_conic hGA hA2 hq0 hqA (by omega)
    have h2 : (A.filter fun p => gy c p ≠ 0 ∧ tslope c p = v.1).card ≤ 2 :=
      card_par_conic hGA hA2 hq0 hqA hcard hAv
    have hsub : (A.filter fun p => ¬ (Nice c p ∧ xpt c p ∈ P)) ⊆
        (A.filter fun p => ¬ Nice c p) ∪ (A.filter fun p => D.card ≤ 8 * badA P A v p) ∪ N1 := by
      intro p hp
      obtain ⟨hpA, hn⟩ := Finset.mem_filter.1 hp
      by_cases hN : Nice c p
      · have hX : xpt c p ∉ P := fun h => hn ⟨hN, h⟩
        by_cases hb : D.card ≤ 8 * badA P A v p
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpA, hb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpA, hN, hX, not_le.1 hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpA, hN⟩))
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have := (Finset.card_le_card hnn).trans (Finset.card_union_le _ _)
    omega

/-!
## A conic set and a line: the exact count
-/

open Classical in
private theorem card_partition {P A : Finset Pt} (hAP : A ⊆ P) {v : Pt}
    (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2) :
    A.card + (ptsOn P v).card + (offAv P A v).card = P.card := by
  have h1 : Disjoint A (ptsOn P v) := Finset.disjoint_left.2 fun a ha hd =>
    hAv a ha (mem_ptsOn.1 hd).2
  have h2 : Disjoint (A ∪ ptsOn P v) (offAv P A v) := Finset.disjoint_left.2 fun x hx he => by
    obtain ⟨-, hxA, hxv⟩ := mem_offAv.1 he
    rcases Finset.mem_union.1 hx with h | h
    · exact hxA h
    · exact hxv (mem_ptsOn.1 h).2
  have h3 : A ∪ ptsOn P v ∪ offAv P A v = P := by
    ext x
    simp only [Finset.mem_union, mem_ptsOn, mem_offAv]
    constructor
    · rintro ((h | h) | h)
      exacts [hAP h, h.1, h.1]
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl hxA)
      by_cases hxv : ht x v.1 = v.2
      · exact Or.inl (Or.inr ⟨hx, hxv⟩)
      · exact Or.inr ⟨hx, hxA, hxv⟩
  have := congrArg Finset.card h3
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1] at this
  exact this

private theorem arith_cl (a b g τ : ℕ)
    (key : a + a * a + 2 * (g * b) < 3 * τ + 13 * g + 5 * (g * g) + b + a * b + g * a)
    (hba : b < a + g) : a ≤ 3 * τ + 15 * g + 5 * (g * g) + 1 := by
  zify at key hba ⊢
  rcases le_or_gt (a : ℤ) b with hab | hab
  · have h1 : (0 : ℤ) ≤ ((g : ℤ) - (b - a) - 1) * a := mul_nonneg (by linarith) (by positivity)
    have h2 : (0 : ℤ) ≤ ((b : ℤ) - a) * (2 * g - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rcases le_or_gt (2 * (g : ℤ)) a with hag | hag
    · have h1 : (0 : ℤ) ≤ ((a : ℤ) - b - 1) * (a + 1 - 2 * g) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : (0 : ℤ) ≤ (g : ℤ) * a := by positivity
      nlinarith
    · nlinarith

open Classical in
/-- A conic set and a line, each with a proportion of the points, the line with less than half,
and the remaining points at most half as many as those of the line: the set is bounded. -/
private theorem conic_line_bound (M : ℕ) (P : Finset Pt) (k : Pt → ℕ) (hF : Few P k) (A : Finset Pt)
    (v : Pt) (hA : ConicSetOn P A v) (hAv : ∀ a ∈ A, ¬ ht a v.1 = v.2)
    (hMA : P.card ≤ M * A.card) (hMD : P.card ≤ M * (ptsOn P v).card)
    (hE : 2 * (offAv P A v).card ≤ (ptsOn P v).card) (hD2 : 2 * (ptsOn P v).card < P.card)
    (hAB : A.card ≤ (P \ A).card + 2) :
    P.card < M * (1000 * (12 + 8 * M * (1 + 2 * (85190 * M)) + 85190 * M +
      8 * M * (1 + 3 * (85190 * M)) + 1) ^ 2) + 1 := by
  obtain ⟨hP, h2, hcov, hsum⟩ := hF
  obtain ⟨hAP, hA2, q, hq0, hqA, hqP, hqv⟩ := hA
  set D := ptsOn P v
  set E := offAv P A v
  set t := (ordl P).card
  set γ0 := 85190 * M
  set K1 := 8 * M * (1 + 2 * γ0)
  set K2 := 8 * M * (1 + 3 * γ0)
  set W := 12 + K1 + γ0 + K2 + 1 with hWdef
  have hpart : A.card + D.card + E.card = P.card := card_partition hAP hAv
  have hPA : (P \ A).card = D.card + E.card := by
    rw [Finset.card_sdiff_of_subset hAP]; omega
  by_contra hn
  push Not at hn
  have hW : 1 ≤ W := by omega
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exfalso
      rw [h, zero_mul] at hMD
      omega
    · exact h
  have hβbig : 1000 * W ^ 2 ≤ D.card := by
    by_contra hc
    push Not at hc
    have : P.card ≤ M * (1000 * W ^ 2) := hMD.trans (Nat.mul_le_mul_left _ hc.le)
    omega
  have hαbig : 1000 * W ^ 2 ≤ A.card := by
    by_contra hc
    push Not at hc
    have : P.card ≤ M * (1000 * W ^ 2) := hMA.trans (Nat.mul_le_mul_left _ hc.le)
    omega
  have hW2 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) W
  -- the points off the conic set and the line are few
  have hγ : E.card ≤ γ0 := by
    have h1 := off_small hP ⟨hAP, hA2, q, hq0, hqA, hqP, hqv⟩ hcov hsum hE
    have h3 : E.card * D.card ≤ γ0 * D.card := by
      calc E.card * D.card ≤ 85190 * P.card := h1
        _ ≤ 85190 * (M * D.card) := Nat.mul_le_mul_left _ hMD
        _ = γ0 * D.card := by ring
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hAv' : ∀ a ∈ A, lnf v a ≠ 0 := fun a ha h => hAv a ha (lnf_eq_zero.1 h)
  have ht2 : 2 * t < P.card := h2
  have hK1 : (A.filter fun a => D.card ≤ 8 * badA P A v a).card ≤ K1 := by
    set S := A.filter fun a => D.card ≤ 8 * badA P A v a
    have h1 : S.card * D.card ≤ 8 * ∑ a ∈ A, badA P A v a := by
      calc S.card * D.card = ∑ a ∈ S, D.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ S, 8 * badA P A v a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2
        _ = 8 * ∑ a ∈ S, badA P A v a := by rw [Finset.mul_sum]
        _ ≤ 8 * ∑ a ∈ A, badA P A v a := Nat.mul_le_mul_left _
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have h3 : ∑ a ∈ A, badA P A v a ≤ t + 2 * (E.card * A.card) := sum_badA_le hP hAP hA2 hAv
    have h4 : S.card * D.card ≤ K1 * D.card := by
      have : E.card * A.card ≤ γ0 * P.card := Nat.mul_le_mul hγ (by omega)
      calc S.card * D.card ≤ 8 * (t + 2 * (E.card * A.card)) := h1.trans (by omega)
        _ ≤ 8 * (P.card + 2 * (γ0 * P.card)) := by omega
        _ = 8 * (1 + 2 * γ0) * P.card := by ring
        _ ≤ 8 * (1 + 2 * γ0) * (M * D.card) := Nat.mul_le_mul_left _ hMD
        _ = K1 * D.card := by ring
    exact Nat.le_of_mul_le_mul_right h4 (by omega)
  have hK2 : (D.filter fun d => D.card ≤ 8 * badD P A d).card ≤ K2 := by
    set S := D.filter fun d => D.card ≤ 8 * badD P A d
    have h1 : S.card * D.card ≤ 8 * ∑ d ∈ D, badD P A d := by
      calc S.card * D.card = ∑ d ∈ S, D.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ S, 8 * badD P A d := Finset.sum_le_sum fun d hd => (Finset.mem_filter.1 hd).2
        _ = 8 * ∑ d ∈ S, badD P A d := by rw [Finset.mul_sum]
        _ ≤ 8 * ∑ d ∈ D, badD P A d := Nat.mul_le_mul_left _
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have h3 : ∑ d ∈ D, badD P A d ≤ t + E.card * A.card + 2 * (E.card * D.card) :=
      sum_badD_le hP hAP hA2 hAv
    have h4 : S.card * D.card ≤ K2 * D.card := by
      have e1 : E.card * A.card ≤ γ0 * P.card := Nat.mul_le_mul hγ (by omega)
      have e2 : E.card * D.card ≤ γ0 * P.card := Nat.mul_le_mul hγ (by omega)
      calc S.card * D.card ≤ 8 * (t + E.card * A.card + 2 * (E.card * D.card)) := h1.trans
            (by omega)
        _ ≤ 8 * (P.card + γ0 * P.card + 2 * (γ0 * P.card)) := by omega
        _ = 8 * (1 + 3 * γ0) * P.card := by ring
        _ ≤ 8 * (1 + 3 * γ0) * (M * D.card) := Nat.mul_le_mul_left _ hMD
        _ = K2 * D.card := by ring
    exact Nat.le_of_mul_le_mul_right h4 (by omega)
  have hKW : K1 + K2 < W := by omega
  have hbig : 8 * (K1 + K2) < 7 * D.card := by omega
  have hcard6 : 6 ≤ A.card := by omega
  have hGA : Gen A := hP.subset hAP
  rcases bc2 hP hAP hA2 hq0 hqA hcard6 hAv' hK1 hK2 hbig with hτ | hmany
  swap
  · have : 25 * D.card < 16 * t + 600 + 80 * E.card := hmany
    omega
  set c := qlCub q v
  set T := A.filter fun p => Nice c p ∧ xpt c p ∈ P
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have htn : ∀ a ∈ T, (a, xpt c a) ∈ sing A D := fun a ha => by
    obtain ⟨haA, hN, hXP⟩ := Finset.mem_filter.1 ha
    exact tangent_single hqA hN haA (mem_ptsOn.2 ⟨hXP, lnf_eq_zero.1 (xpt_on_v hN (hqA a haA))⟩)
  have htnE : ∀ e ∈ E, (T.filter fun a => On e a (xpt c a)).card ≤ 2 := fun e he => by
    obtain ⟨heP, heA, hev⟩ := mem_offAv.1 he
    exact card_tangents_through hGA hA2 hqA (fun h => (hqP e heP h).elim heA hev) hTA
      (fun p hp => (Finset.mem_filter.1 hp).2.1) hAv'
  have hb1 : 3 * T.card + A.card * A.card + 2 * (E.card * D.card) ≤
      2 * t + A.card + A.card * D.card + E.card * A.card + 12 * E.card +
        5 * (E.card * E.card) := bc1 hP hAP hA2 hAv hTA htn htnE
  have hTc : T.card + (A.filter fun p => ¬ (Nice c p ∧ xpt c p ∈ P)).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun p => Nice c p ∧ xpt c p ∈ P)
  -- the arithmetic
  have hτ' : (A.filter fun p => ¬ (Nice c p ∧ xpt c p ∈ P)).card ≤ 12 + K1 := hτ
  have hbα : D.card < A.card + E.card := by omega
  have hγW : E.card ≤ W := by omega
  have hτW : 12 + K1 ≤ W := by omega
  set a := A.card
  set b := D.card
  set g := E.card
  set τ := (A.filter fun p => ¬ (Nice c p ∧ xpt c p ∈ P)).card
  have key : a + a * a + 2 * (g * b) < 3 * τ + 13 * g + 5 * (g * g) + b + a * b + g * a := by
    omega
  have hgW2 : g * g ≤ W ^ 2 := by rw [sq]; exact Nat.mul_le_mul hγW hγW
  have := arith_cl a b g τ key hbα
  omega

/-!
## A conic set with at most half of the points
-/

open Classical in
/-- A conic set minus the points of a line is a conic set relative to the line. -/
private theorem conicSetOn_of {P A : Finset Pt} (hA : ConicSet P A) (w : Pt) :
    ConicSetOn P (A.filter fun a => ¬ ht a w.1 = w.2) w := by
  obtain ⟨hAP, hA2, q, hq0, hqA, hqP⟩ := hA
  refine ⟨fun a ha => hAP (Finset.mem_filter.1 ha).1, fun u => (Finset.card_le_card
    (ptsOn_mono (Finset.filter_subset _ _) u)).trans (hA2 u), q, hq0,
    fun a ha => hqA a (Finset.mem_filter.1 ha).1, fun a ha h => ?_, ?_⟩
  · by_cases hw : ht a w.1 = w.2
    · exact Or.inr hw
    · exact Or.inl (Finset.mem_filter.2 ⟨hqP a ha h, hw⟩)
  · refine le_trans (Finset.card_le_card fun d hd => ?_) (hA2 w)
    obtain ⟨hd, hq⟩ := Finset.mem_filter.1 hd
    exact mem_ptsOn.2 ⟨hqP d (mem_ptsOn.1 hd).1 hq, (mem_ptsOn.1 hd).2⟩

open Classical in
/-- The case of a conic set holding at most two more points than the rest of the set. -/
private theorem conic_bound_small' (M : ℕ) : ∃ N : ℕ, ∀ P : Finset Pt, ∀ k : Pt → ℕ, Few P k →
    ¬ OnLine P → ∀ A, ConicSet P A → P.card ≤ M * A.card → A.card ≤ (P \ A).card + 2 →
    P.card < N := by
  set M2 := 12170 * M * M + 3 * M + 1
  obtain ⟨N1, h1⟩ := conic_centres (2 * M2)
  set N2 := M2 * (1000 * (12 + 8 * M2 * (1 + 2 * (85190 * M2)) + 85190 * M2 +
      8 * M2 * (1 + 3 * (85190 * M2)) + 1) ^ 2) + 1
  refine ⟨N1 + N2 + 100000 * M * M + 100, fun P k hF hL A hA hMA hAB => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨hP, h2, hcov, hsum⟩ := hF
  have hAP : A ⊆ P := hA.1
  have hA2 := hA.2.1
  -- a point of the conic set with few classes
  obtain ⟨p, hpA, hkp⟩ : ∃ p ∈ A, k p ≤ 6085 * M := by
    by_contra hc
    push Not at hc
    have e1 : ∑ p ∈ A, (6085 * M + 1) ≤ ∑ p ∈ A, k p := Finset.sum_le_sum fun p hp => hc p hp
    have e2 : ∑ p ∈ A, k p ≤ ∑ p ∈ P, k p := Finset.sum_le_sum_of_subset hAP
    rw [Finset.sum_const, smul_eq_mul] at e1
    nlinarith
  obtain ⟨w, hw⟩ := line_from_conic hP hA hpA (hcov p (hAP hpA))
  set D := ptsOn P w
  have hwD : A.card ≤ 6085 * M * (D.card + 7) + 1 :=
    hw.trans (by have := Nat.mul_le_mul_right (D.card + 7) hkp; omega)
  have hMD : P.card ≤ M2 * D.card := by
    have e1 : P.card ≤ M * (6085 * M * (D.card + 7) + 1) := hMA.trans (Nat.mul_le_mul_left M hwD)
    have e2 : M * (6085 * M * (D.card + 7) + 1) = 6085 * M * M * D.card + (42595 * M * M + M) := by
      ring
    have e3 : 2 * (42595 * M * M + M) ≤ P.card := by nlinarith
    have e4 : P.card ≤ 12170 * M * M * D.card := by nlinarith
    calc P.card ≤ 12170 * M * M * D.card := e4
      _ ≤ M2 * D.card := Nat.mul_le_mul_right _ (by omega)
  by_cases hD : P.card ≤ 2 * D.card
  · have hQ : ∃ x ∈ P, ¬ ht x w.1 = w.2 := by
      by_contra hc
      push Not at hc
      exact hL ⟨w, hc⟩
    have := near_pencil hP w hQ hD
    omega
  push Not at hD
  set A' := A.filter fun a => ¬ ht a w.1 = w.2
  have hA'A : A.card ≤ A'.card + 2 := by
    have e1 : (A.filter fun a => ht a w.1 = w.2).card + A'.card = A.card :=
      Finset.card_filter_add_card_filter_not (s := A) (fun a => ht a w.1 = w.2)
    have e2 : (A.filter fun a => ht a w.1 = w.2).card ≤ 2 := by
      refine le_trans (Finset.card_le_card fun a ha => ?_) (hA2 w)
      obtain ⟨ha, h⟩ := Finset.mem_filter.1 ha
      exact mem_ptsOn.2 ⟨ha, h⟩
    omega
  have hMA' : P.card ≤ M2 * A'.card := by
    have e1 : P.card ≤ M * A'.card + 2 * M := by nlinarith
    have e2 : 4 * M ≤ P.card := by nlinarith
    have e3 : P.card ≤ 2 * M * A'.card := by nlinarith
    calc P.card ≤ 2 * M * A'.card := e3
      _ ≤ M2 * A'.card := Nat.mul_le_mul_right _ (by
          change 2 * M ≤ 12170 * M * M + 3 * M + 1
          nlinarith)
  have hAB' : A'.card ≤ (P \ A').card + 2 := by
    have e1 : (P \ A).card ≤ (P \ A').card := Finset.card_le_card fun x hx => by
      obtain ⟨hxP, hxA⟩ := Finset.mem_sdiff.1 hx
      exact Finset.mem_sdiff.2 ⟨hxP, fun h => hxA (Finset.mem_filter.1 h).1⟩
    have e2 : A'.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hA'v : ∀ a ∈ A', ¬ ht a w.1 = w.2 := fun a ha => (Finset.mem_filter.1 ha).2
  have hF : Few P k := ⟨hP, h2, hcov, hsum⟩
  by_cases hE : 2 * (offAv P A' w).card ≤ D.card
  · have := conic_line_bound M2 P k hF A' w (conicSetOn_of hA w) hA'v hMA' hMD hE hD hAB'
    omega
  · push Not at hE
    have hsub : offAv P A' w ⊆ offAv P A w := by
      intro x hx
      obtain ⟨hx, hxA, hxw⟩ := mem_offAv.1 hx
      exact mem_offAv.2 ⟨hx, fun h => hxA (Finset.mem_filter.2 ⟨h, hxw⟩), hxw⟩
    have hb := h1 P k hF A w hA (hMA.trans (Nat.mul_le_mul_right _ (by omega)))
      (hMD.trans (Nat.mul_le_mul_right _ (by omega)))
      (hMD.trans ((Nat.mul_le_mul_left M2 (hE.le.trans
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)))).trans_eq (by ring)))
    omega

/-!
## Point sets with fewer ordinary lines than half their size are bounded
-/

/-- The case of a conic. -/
private theorem conic_bound (M : ℕ) : ∃ N : ℕ, ∀ P : Finset Pt, ∀ k : Pt → ℕ, Few P k → ¬ OnLine P →
    ∀ A, ConicSet P A → P.card ≤ M * A.card → P.card < N := by
  obtain ⟨N, hN⟩ := conic_bound_small' M
  refine ⟨N, fun P k hF hL A hA hM => ?_⟩
  by_cases hs : A.card ≤ (P \ A).card + 2
  · exact hN P k hF hL A hA hM hs
  · exfalso
    have := many_chords hF.1 hA.1 hA.2.1 (by omega)
    have := hF.2.1
    omega

/-- Large non-collinear sets with distinct abscissas have at least half as many ordinary
lines as points. -/
private theorem main_pt : ∃ N : ℕ, ∀ P : Finset Pt, Gen P → N ≤ P.card → ¬ OnLine P →
    P.card ≤ 2 * (ordl P).card := by
  obtain ⟨N, hN⟩ := conic_bound 1000000
  refine ⟨N + 6000006000000, fun P hP hn hL => ?_⟩
  by_contra! hlt
  obtain ⟨-, k, hk1, hk2⟩ := cover hP (by omega)
  have hF : Few P k := ⟨hP, hlt, fun p hp => (hk2 p hp).2, hk1⟩
  rcases large_curve P k hF hL (by omega) with ⟨c, hc0, hc, hcM⟩ | ⟨A, hA, hAM⟩
  · have := cubic_bound' 1000000 P k hF c hc0 hc hcM
    omega
  · have := hN P k hF hL A hA hAM
    omega

/-!
## From the Euclidean plane to coordinates with distinct abscissas
-/

/-- The sheared coordinates of a point of the Euclidean plane. -/
private noncomputable def shear (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Pt := (x 0 + t * x 1, x 1)

private theorem shear_injective (t : ℝ) : Function.Injective (shear t) := by
  intro x y h
  simp only [shear, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · have h1 := h.1
    rw [h.2] at h1
    simp only [Fin.zero_eta]; linarith
  · exact h.2

private theorem exists_shear (s : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ t : ℝ, Set.InjOn (fun x => (shear t x).1) (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  obtain ⟨t, ht⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ))
    ((s ×ˢ s).image fun x => (x.2 0 - x.1 0) / (x.1 1 - x.2 1))
  refine ⟨t, fun x hx y hy h => ?_⟩
  simp only [shear] at h
  by_cases h1 : x 1 = y 1
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [h1] at h; linarith
    · exact h1
  · exfalso
    refine ht.2 (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩)
    simp only
    rw [div_eq_iff (sub_ne_zero.2 h1)]
    linarith

private theorem shear_lineMap (t : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    shear t (AffineMap.lineMap a b r) =
      ((shear t a).1 + r * ((shear t b).1 - (shear t a).1),
        (shear t a).2 + r * ((shear t b).2 - (shear t a).2)) := by
  simp only [shear, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

private theorem ht_shear_lineMap {t : ℝ} {a b : EuclideanSpace ℝ (Fin 2)} {v : Pt}
    (ha : ht (shear t a) v.1 = v.2) (hb : ht (shear t b) v.1 = v.2) (r : ℝ) :
    ht (shear t (AffineMap.lineMap a b r)) v.1 = v.2 := by
  rw [shear_lineMap]
  unfold ht at *
  simp only at *
  linear_combination (1 - r) * ha + r * hb

/-- The Euclidean form of the main bound. -/
private theorem euclid_bound : ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ s.card →
    ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) →
    s.card ≤ 2 * ({L | ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧
      ∀ r ∈ s, r ∈ L → r = p ∨ r = q} :
        Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).ncard := by
  classical
  obtain ⟨N, hN⟩ := main_pt
  refine ⟨N, fun s hs hcol => ?_⟩
  obtain ⟨t, hinj⟩ := exists_shear s
  set P := s.image (shear t) with hPdef
  have hcard : P.card = s.card := Finset.card_image_of_injective _ (shear_injective t)
  have hmem : ∀ x, x ∈ P ↔ ∃ a ∈ s, shear t a = x := fun x => by simp [hPdef]
  have hGen : Gen P := by
    intro x hx y hy h
    obtain ⟨a, ha, rfl⟩ := (hmem x).1 hx
    obtain ⟨b, hb, rfl⟩ := (hmem y).1 hy
    rw [hinj ha hb h]
  have hL : ¬ OnLine P := by
    rintro ⟨v, hv⟩
    refine hcol ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · rw [Finset.coe_empty]; exact collinear_empty ℝ _
    rw [collinear_iff_of_mem (Finset.mem_coe.2 ha₀)]
    refine ⟨!₂[1 - t * v.1, v.1], fun a ha => ⟨(shear t a).1 - (shear t a₀).1, ?_⟩⟩
    have h1 := hv _ ((hmem _).2 ⟨a, ha, rfl⟩)
    have h2 := hv _ ((hmem _).2 ⟨a₀, ha₀, rfl⟩)
    simp only [OrdinaryLines.ht, shear] at h1 h2
    simp only [shear]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, vadd_eq_add, smul_eq_mul]
      simp only [Fin.isValue, Matrix.cons_val_zero]
      linear_combination -t * h1 + t * h2
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, vadd_eq_add, smul_eq_mul]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination h1 - h2
  have hmain := hN P hGen (by omega) hL
  set O := ({L | ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧
      ∀ r ∈ s, r ∈ L → r = p ∨ r = q} : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
  have hfin : O.Finite := by
    refine ((s ×ˢ s).finite_toSet.image fun x => line[ℝ, x.1, x.2]).subset ?_
    rintro L ⟨p, hp, q, hq, -, rfl, -⟩
    exact ⟨(p, q), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp, hq⟩), rfl⟩
  have key : (ordl P).card ≤ hfin.toFinset.card := by
    refine card_le_of_rel (fun v L => ∀ r ∈ s, r ∈ L ↔ ht (shear t r) v.1 = v.2) ?_ ?_
    · intro v hv
      obtain ⟨hv1, hv2⟩ := mem_ordl.1 hv
      obtain ⟨x, y, hxy, hpts⟩ := Finset.card_eq_two.1 hv2
      have hx : x ∈ ptsOn P v := by rw [hpts]; simp
      have hy : y ∈ ptsOn P v := by rw [hpts]; simp
      obtain ⟨hxP, hxv⟩ := mem_ptsOn.1 hx
      obtain ⟨hyP, hyv⟩ := mem_ptsOn.1 hy
      obtain ⟨a, ha, rfl⟩ := (hmem x).1 hxP
      obtain ⟨b, hb, rfl⟩ := (hmem y).1 hyP
      have hab : a ≠ b := fun e => hxy (by rw [e])
      have back : ∀ r ∈ s, ht (shear t r) v.1 = v.2 → r = a ∨ r = b := by
        intro r hr h
        have : shear t r ∈ ptsOn P v := mem_ptsOn.2 ⟨(hmem _).2 ⟨r, hr, rfl⟩, h⟩
        rw [hpts] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e
        · exact Or.inl (shear_injective t e)
        · exact Or.inr (shear_injective t e)
      have fwd : ∀ r, r ∈ line[ℝ, a, b] → ht (shear t r) v.1 = v.2 := by
        intro r hr
        obtain ⟨τ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hr
        exact ht_shear_lineMap hxv hyv τ
      refine ⟨line[ℝ, a, b], hfin.mem_toFinset.2 ⟨a, ha, b, hb, hab, rfl, fun r hr h =>
        back r hr (fwd r h)⟩, fun r hr => ⟨fwd r, fun h => ?_⟩⟩
      rcases back r hr h with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
    · intro v hv v' hv' L h h'
      obtain ⟨hv1, hv2⟩ := mem_ordl.1 hv
      obtain ⟨x, y, hxy, hpts⟩ := Finset.card_eq_two.1 hv2
      have hx : x ∈ ptsOn P v := by rw [hpts]; simp
      have hy : y ∈ ptsOn P v := by rw [hpts]; simp
      obtain ⟨hxP, hxv⟩ := mem_ptsOn.1 hx
      obtain ⟨hyP, hyv⟩ := mem_ptsOn.1 hy
      obtain ⟨a, ha, rfl⟩ := (hmem x).1 hxP
      obtain ⟨b, hb, rfl⟩ := (hmem y).1 hyP
      have h1 := (h' a ha).1 ((h a ha).2 hxv)
      have h2 := (h' b hb).1 ((h b hb).2 hyv)
      exact (eq_ln (hGen.ne hxP hyP hxy) hxv hyv).trans (eq_ln (hGen.ne hxP hyP hxy) h1 h2).symm
  have : hfin.toFinset.card = O.ncard := (Set.ncard_eq_toFinset_card O hfin).symm
  omega

end MathlibExt.Geometry.OrdinaryLines

@[expose] public section

namespace MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted

/-- The ordinary lines of `s`: lines through two distinct points of `s` containing no other point
of `s`. -/
def ordinaryLines (s : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧ ∀ r ∈ s, r ∈ L → r = p ∨ r = q}

/-- Erdős Problem 210, "how fast": `f(n) ≥ n / 2` for all large `n`. -/
def ordinaryLinesAtLeastHalf : Prop :=
  ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ s.card →
    ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) → s.card ≤ 2 * (ordinaryLines s).ncard

/--
Resolved true: Green and Tao proved that `n` points of `ℝ²` not all on a line, with `n` larger than
an absolute constant, determine at least `n / 2` ordinary lines (at least `3 ⌊n / 4⌋` for odd `n`);
`n / 2` is attained for even `n`. Source: T. F. Bloom, Erdős Problems, Problem #210,
https://www.erdosproblems.com/210 (status PROVED); resolution: T. S. Motzkin, The lines and planes
connecting the points of a finite set, Trans. Amer. Math. Soc. 70 (1951), 451-464; B. Green and T.
Tao, On sets defining few ordinary lines, Discrete Comput. Geom. 50 (2013), 409-468, Motzkin: f(n) →
∞; Green-Tao (Dirac-Motzkin conjecture for large n): n ≥ n₀ points not all on a line span at least
n/2 ordinary lines (erdosproblems.com/210), https://doi.org/10.1007/s00454-013-9518-9.
-/
public theorem ordinaryLinesAtLeastHalf_holds : ordinaryLinesAtLeastHalf :=
  MathlibExt.Geometry.OrdinaryLines.euclid_bound

end MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted
