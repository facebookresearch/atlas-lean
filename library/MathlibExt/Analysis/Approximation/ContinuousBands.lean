/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Sharp uniform approximation with prescribed continuous values

For a bounded real function, the local limsup and liminf give the full interval in which a
continuous approximant of a given accuracy can lie. On normal paracompact spaces these local
constraints suffice, even with a prescribed continuous trace on a closed set. Without trace
constraints the best uniform error is half the largest local oscillation, interpreted as a
supremum; an approximant attains it.
-/

public section

open Set Filter Metric
open scoped Topology

namespace MathlibExt.ContinuousBands

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {M : ℝ}

private lemma upper_sc (hb : ∀ x, |f x| ≤ M) : UpperSemicontinuous fun x ↦ limsup f (𝓝 x) := by
  intro x a ha; obtain ⟨t, ht, hta⟩ := exists_between ha
  have near := eventually_lt_of_limsup_lt ht (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).2))
  filter_upwards [near.eventually_nhds] with y hy
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le (𝓝 y) fun z ↦ (abs_le.mp (hb z)).1)
    (hy.mono fun _ hz ↦ hz.le)).trans_lt hta

private lemma lower_sc (hb : ∀ x, |f x| ≤ M) : LowerSemicontinuous fun x ↦ liminf f (𝓝 x) := by
  intro x a ha; obtain ⟨t, hat, ht⟩ := exists_between ha
  have near := eventually_lt_of_lt_liminf ht (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).1))
  filter_upwards [near.eventually_nhds] with y hy
  exact hat.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le (𝓝 y) fun z ↦ (abs_le.mp (hb z)).2)
    (hy.mono fun _ hz ↦ hz.le))

private lemma select_interval [NormalSpace X] [ParacompactSpace X] {a b : X → ℝ}
    (ha : UpperSemicontinuous a) (hb : LowerSemicontinuous b) (hle : ∀ x, a x ≤ b x) :
    ∃ g : C(X, ℝ), ∀ x, g x ∈ Icc (a x) (b x) := by
  have hemi : LowerHemicontinuous fun x ↦ Icc (a x) (b x) := by
    apply lowerHemicontinuous_iff.mpr; intro x; apply lowerHemicontinuousAt_iff.mpr
    rintro U hU ⟨v, hv, hmem⟩; obtain ⟨ε, hε, inc⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hmem)
    filter_upwards [ha x (v+ε) (by linarith [hv.1]), hb x (v-ε) (by linarith [hv.2])] with y hi lo
    let w := max (a y) (min v (b y))
    refine ⟨w, ⟨le_max_left .., max_le (hle y) (min_le_right ..)⟩, inc ?_⟩
    rw [Real.ball_eq_Ioo]; exact ⟨lt_of_lt_of_le (lt_min (by linarith) lo) (le_max_right ..),
      max_lt hi ((min_le_left ..).trans_lt (by linarith))⟩
  obtain ⟨g, cg, good⟩ := hemi.exists_continuous_selection
    (fun x ↦ ⟨a x, le_rfl, hle x⟩) (fun _ ↦ convex_Icc ..) (fun _ ↦ isClosed_Icc)
  exact ⟨⟨g, cg⟩, good⟩

/-- **A continuous function stays within tolerance exactly inside the local envelope bounds.**
For a bounded real function $f$ on a topological space and a continuous real $g$, the bound
$|g-f|\le r$ holds everywhere if and only if $g(x)$ lies between the local limsup of $f$ minus
$r$ and the local liminf of $f$ plus $r$ at every point. Neighborhoods include their center.

Source: proved here. -/
theorem error_iff_envelopes (hb : ∀ x, |f x| ≤ M) (g : C(X, ℝ)) (r : ℝ) :
    (∀ x, |g x - f x| ≤ r) ↔ ∀ x, g x ∈ Icc (limsup f (𝓝 x) - r) (liminf f (𝓝 x) + r) := by
  constructor
  · intro H x
    have up := (g.continuous.tendsto x).add_const r
    have lo := (g.continuous.tendsto x).sub_const r
    have h1 := limsup_le_limsup (f := 𝓝 x) (u := f) (v := fun y ↦ g y + r)
      (Eventually.of_forall fun y ↦ by linarith [(abs_le.mp (H y)).1])
      (isCoboundedUnder_le_of_le _ fun y ↦ (abs_le.mp (hb y)).1) up.isBoundedUnder_le
    have h2 := liminf_le_liminf (f := 𝓝 x) (v := fun y ↦ g y - r) (u := f)
      (Eventually.of_forall fun y ↦ by linarith [(abs_le.mp (H y)).2]) lo.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_le _ fun y ↦ (abs_le.mp (hb y)).2)
    rw [up.limsup_eq] at h1; rw [lo.liminf_eq] at h2; exact ⟨by linarith, by linarith⟩
  · intro H x
    have low : liminf f (𝓝 x) ≤ f x := liminf_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).1)) fun _ h ↦ mem_of_mem_nhds h
    have high : f x ≤ limsup f (𝓝 x) := le_limsup_of_le (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).2)) fun _ h ↦ mem_of_mem_nhds h
    exact abs_le.mpr ⟨by linarith [(H x).1], by linarith [(H x).2]⟩

/-- **Closed-set interpolation at a prescribed uniform approximation error.**
Let $f$ be bounded and real-valued on a normal paracompact space, and prescribe a continuous
real trace on a closed set $A$. A continuous extension within error $r$ of $f$ exists exactly
when the local oscillation of $f$ is at most $2r$ everywhere and each prescribed value belongs
to the interval from local limsup minus $r$ to local liminf plus $r$. Equality is allowed.

Source: proved here. -/
theorem prescribed_iff [NormalSpace X] [ParacompactSpace X] (hb : ∀ x, |f x| ≤ M)
    {A : Set X} (hA : IsClosed A) (p : C(A, ℝ)) (r : ℝ) :
    (∃ g : C(X, ℝ), g.restrict A = p ∧ ∀ x, |g x - f x| ≤ r) ↔
      (∀ x, limsup f (𝓝 x) - liminf f (𝓝 x) ≤ 2*r) ∧
        ∀ x : A, p x ∈ Icc (limsup f (𝓝 x.val) - r) (liminf f (𝓝 x.val) + r) := by
  constructor
  · rintro ⟨g, eq, err⟩; have H := (error_iff_envelopes hb g r).mp err
    exact ⟨fun x ↦ by linarith [(H x).1, (H x).2], fun x ↦ eq ▸ H x.val⟩
  · rintro ⟨osc, pin⟩; classical
    obtain ⟨q, hq⟩ := p.exists_restrict_eq hA
    let u x := limsup f (𝓝 x) - r
    let l x := liminf f (𝓝 x) + r
    have hu : UpperSemicontinuous u := by
      simpa only [u, sub_eq_add_neg] using (upper_sc hb).add (upperSemicontinuous_const (z := -r))
    have hl : LowerSemicontinuous l := (lower_sc hb).add lowerSemicontinuous_const
    have agree (x : X) (hx : x ∈ A) : q x ∈ Icc (u x) (l x) := by
      have e := congrArg (fun g : C(A, ℝ) ↦ g ⟨x,hx⟩) hq; exact e ▸ pin ⟨x,hx⟩
    let a x := if x ∈ A then q x else u x
    let b x := if x ∈ A then q x else l x
    have closed_off {x : X} (hx : x ∉ A) : ∀ᶠ y in 𝓝 x, y ∉ A := hA.isOpen_compl.mem_nhds hx
    have ha : UpperSemicontinuous a := by
      intro x t ht; by_cases hx : x ∈ A
      · have hq' : q x < t := by simpa [a,hx] using ht
        have h2 := hu x t ((agree x hx).1.trans_lt hq')
        filter_upwards [q.continuous.upperSemicontinuous x t hq', h2] with y hqv huv
        by_cases hy : y ∈ A
        · simpa only [a, ite_eq_left hy] using hqv
        · simpa only [a, ite_eq_right hy] using huv
      · filter_upwards [closed_off hx, hu x t (by simpa [a,hx] using ht)] with y hy h
        simpa [a,hy] using h
    have hb' : LowerSemicontinuous b := by
      intro x t ht; by_cases hx : x ∈ A
      · have hq' : t < q x := by simpa [b,hx] using ht
        have h2 := hl x t (hq'.trans_le (agree x hx).2)
        filter_upwards [q.continuous.lowerSemicontinuous x t hq', h2] with y hqv hlv
        by_cases hy : y ∈ A
        · simpa only [b, ite_eq_left hy] using hqv
        · simpa only [b, ite_eq_right hy] using hlv
      · filter_upwards [closed_off hx, hl x t (by simpa [b,hx] using ht)] with y hy h
        simpa [b,hy] using h
    obtain ⟨g, band⟩ := select_interval ha hb' (fun x ↦ by
      by_cases hx : x ∈ A
      · simp [a,b,hx]
      · simp only [a,b,hx,ite_false,u,l]; linarith [osc x])
    refine ⟨g, ?_, (error_iff_envelopes hb g r).mpr (fun x ↦ ?_)⟩
    · ext x; have h := band x.val; rw [← hq]
      exact le_antisymm (by simpa [a,b,x.property] using h.2) (by simpa [a,b,x.property] using h.1)
    · by_cases hx : x ∈ A
      · have h := band x; have eq : g x = q x := le_antisymm (by simpa [b,hx] using h.2)
          (by simpa [a,hx] using h.1)
        rw [eq]; exact agree x hx
      · simpa [a,b,hx,u,l] using band x

/-- **The best uniform error of a continuous approximant is half the supremal local oscillation.**
For a bounded real function on a normal paracompact space, the least nonnegative uniform
error bound achievable by a continuous real function is half the supremum of the local
limsup-minus-liminf gaps. Zero is included so the formula also covers an empty domain.

Source: proved here. -/
theorem least_error [NormalSpace X] [ParacompactSpace X] (hb : ∀ x, |f x| ≤ M) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ g : C(X, ℝ), ∀ x, |g x - f x| ≤ r}
      (sSup (insert 0 (range fun x ↦ (limsup f (𝓝 x) - liminf f (𝓝 x)) / 2))) := by
  let d x := (limsup f (𝓝 x) - liminf f (𝓝 x)) / 2
  let S := insert 0 (range d)
  have z : (0 : ℝ) ∈ S := mem_insert ..
  have bound : BddAbove S := ⟨max M 0, fun a ha ↦ by
    rcases ha with rfl | ⟨x,rfl⟩
    · exact le_max_right ..
    · have U := limsup_le_of_le (isCoboundedUnder_le_of_le (𝓝 x) fun y ↦ (abs_le.mp (hb y)).1)
        (Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).2)
      have L := le_liminf_of_le (isCoboundedUnder_ge_of_le (𝓝 x) fun y ↦ (abs_le.mp (hb y)).2)
        (Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).1)
      dsimp [d]; linarith [le_max_left M 0]⟩
  have point (x : X) : d x ≤ sSup S := le_csSup bound (Or.inr (mem_range_self x))
  have nonneg := le_csSup bound z
  obtain ⟨g, _, hg⟩ := (prescribed_iff hb isClosed_empty (ContinuousMap.const _ 0) (sSup S)).mpr
    ⟨fun x ↦ by have h := point x; dsimp [d] at h; linarith, fun x ↦ x.property.elim⟩
  refine ⟨⟨nonneg, g, hg⟩, ?_⟩
  rintro r ⟨hr, g, err⟩; apply csSup_le ⟨0,z⟩; rintro a (rfl | ⟨x,rfl⟩)
  · exact hr
  · have H := (error_iff_envelopes hb g r).mp err x; dsimp [d]; linarith [H.1, H.2]

end MathlibExt.ContinuousBands
