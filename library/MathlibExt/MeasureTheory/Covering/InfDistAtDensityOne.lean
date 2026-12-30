/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distance to a set at a point of density one

If a set $A \subseteq \mathbb{R}^n$ has Lebesgue density one at a point $x$, then every point of the
ball $B(x, r)$ lies within distance $o(r)$ of $A$ as $r \to 0^+$. The page states this for a level
set $A = \{u = t\}$ of a Lipschitz function $u$ and a point $x \in A$; the result here holds for
any set $A$ and any point $x$.

## Implementation notes

* $\mathbb{R}^n$ is `EuclideanSpace ℝ (Fin n)` with the Lebesgue measure `MeasureTheory.volume`;
  on a set that is not measurable, `MeasureTheory.volume` is the Lebesgue outer measure. The density
  ratio is in `ℝ≥0∞`, and the limits are along `nhdsWithin 0 (Set.Ioi 0)`.
* $\sup_{y \in B(x,r)} \operatorname{dist}(y, A)$ is
  `sSup ((fun y => Metric.infDist y A) '' Metric.ball x r)`, and $\operatorname{dist}(y, A)$ is
  `Metric.infDist y A`.
* `tendsto_inv_mul_sSup_infDist_of_density_one` is the result for any set $A$;
  `tendsto_inv_mul_sSup_infDist_levelSet_of_lipschitz` is the page's statement, a specialization.
* The proof compares volumes of balls (Mathlib's `MeasureTheory.Measure.addHaar_ball_of_pos`).
* Related declarations: `MeasureTheory.Measure.eventually_nonempty_inter_smul_of_density_one` and
  `MeasureTheory.Measure.tendsto_addHaar_inter_smul_one_of_density_one`.

## References

* [Juha Kinnunen, *Sobolev Spaces*][kinnunen2026sobolev] (not read; unverified)
* [Juha Kinnunen, *Real Analysis*][kinnunen2026real] (not read; unverified)
-/

public section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace MathlibExt.MeasureTheory

/-- **Distance to a set at a point of density one.** Let $n$ be a natural number, let
$A \subseteq \mathbb{R}^n$ be any set and let $x \in \mathbb{R}^n$ be a point at which $A$ has
Lebesgue density one, that is, $|A \cap B(x,r)| / |B(x,r)| \to 1$ as $r \to 0^+$, where $B(x,r)$ is
the open Euclidean ball of radius $r$ centered at $x$ and $|E|$ is the Lebesgue outer measure of
$E$. Then $\frac{1}{r} \sup_{y \in B(x,r)} \operatorname{dist}(y, A) \to 0$ as $r \to 0^+$, where
$\operatorname{dist}(y, A) = \inf_{z \in A} |y - z|$. The point $x$ need not lie in $A$; for
$r > 0$ the supremum is finite.

Source: derived here, with the density-one notion of [Juha Kinnunen, *Real Analysis* (§2.5,
Definition 2.36, p. 53)][kinnunen2026real] (not read; unverified). -/
theorem tendsto_inv_mul_sSup_infDist_of_density_one {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hA : Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ => r⁻¹ * sSup ((fun y => infDist y A) '' ball x r)) (𝓝[>] 0) (𝓝 0) := by
  -- For every `c ∈ (0, 1]`, eventually every point of `B(x, r)` is within `c r` of `A`.
  have key : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x r, infDist y A ≤ c * r := by
    intro c hc0 hc1
    set d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    set δ : ℝ≥0∞ := ENNReal.ofReal ((c / 2) ^ d)
    have hδ0 : δ ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos (by positivity) _)).ne'
    have hδtop : δ ≠ ∞ := ENNReal.ofReal_ne_top
    have hlt : (1 : ℝ≥0∞) - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 - δ < volume (A ∩ ball x s) / volume (ball x s) :=
      hA.eventually (lt_mem_nhds hlt)
    have htwo : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos two_pos hr
    filter_upwards [htwo.eventually hev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    intro y hy
    refine le_of_not_gt fun hcon => ?_
    have hcr : 0 < c * r := mul_pos hc0 hr0
    have hsub : ball y (c * r) ⊆ ball x (2 * r) := by
      intro z hz
      rw [mem_ball] at hz hy ⊢
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < c * r + r := add_lt_add hz hy
        _ ≤ 2 * r := by nlinarith
    have hdisj : Disjoint (A ∩ ball x (2 * r)) (ball y (c * r)) := by
      rw [Set.disjoint_left]
      intro z hzA hzy
      have h1 : infDist y A ≤ dist y z := infDist_le_dist_of_mem hzA.1
      rw [mem_ball, dist_comm] at hzy
      exact absurd (h1.trans_lt hzy) (not_lt.2 hcon.le)
    have hadd : volume (A ∩ ball x (2 * r)) + volume (ball y (c * r)) ≤
        volume (ball x (2 * r)) := by
      rw [← measure_union hdisj measurableSet_ball]
      exact measure_mono (Set.union_subset Set.inter_subset_right hsub)
    have hV0 : volume (ball x (2 * r)) ≠ 0 :=
      (measure_ball_pos volume x (mul_pos two_pos hr0)).ne'
    have hVtop : volume (ball x (2 * r)) ≠ ∞ := measure_ball_lt_top.ne
    have h1 : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≠ 0 :=
      (measure_ball_pos volume 0 one_pos).ne'
    have h1top : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≠ ∞ := measure_ball_lt_top.ne
    have hratio : volume (ball y (c * r)) / volume (ball x (2 * r)) = δ := by
      rw [Measure.addHaar_ball_of_pos volume y hcr,
        Measure.addHaar_ball_of_pos volume x (mul_pos two_pos hr0),
        ENNReal.mul_div_mul_right _ _ h1 h1top,
        ← ENNReal.ofReal_div_of_pos (pow_pos (mul_pos two_pos hr0) _), ← div_pow]
      congr 2
      field_simp
    have hsum : volume (A ∩ ball x (2 * r)) / volume (ball x (2 * r)) + δ ≤ 1 := by
      rw [← hratio, ENNReal.div_add_div_same, ← ENNReal.div_self hV0 hVtop]
      exact ENNReal.div_le_div_right hadd _
    exact absurd hr (not_lt.2 (ENNReal.le_sub_of_add_le_right hδtop hsum))
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine ha.trans_le (mul_nonneg (inv_nonneg.2 hr.le) (Real.sSup_nonneg ?_))
    rintro _ ⟨y, -, rfl⟩
    exact infDist_nonneg
  · have hc0 : 0 < min (b / 2) 1 := lt_min (half_pos hb) one_pos
    filter_upwards [key _ hc0 (min_le_right _ _), self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    have hS : sSup ((fun y => infDist y A) '' ball x r) ≤ min (b / 2) 1 * r := by
      refine csSup_le ((nonempty_ball.2 hr0).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hr y hy
    calc r⁻¹ * sSup ((fun y => infDist y A) '' ball x r) ≤ r⁻¹ * (min (b / 2) 1 * r) :=
          mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hr0.le)
      _ = min (b / 2) 1 := by field_simp
      _ < b := (min_le_left _ _).trans_lt (half_lt_self hb)

/-- **Distance to a Lipschitz level set at a point of density one.** Let $n \ge 1$, let
$u : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz, so that $|u(y) - u(z)| \le L |y - z|$ for all
$y, z$ and some $L \ge 0$, let $t \in \mathbb{R}$ and $A = \{z : u(z) = t\}$, and let $x \in A$ be
a point at which $A$ has Lebesgue density one, that is,
$|A \cap B(x,r)| / |B(x,r)| \to 1$ as $r \to 0^+$, where $B(x,r)$ is the open Euclidean ball of
radius $r$ centered at $x$ and $|E|$ is the Lebesgue measure of $E$. Then
$\frac{1}{r} \sup_{y \in B(x,r)} \operatorname{dist}(y, A) \to 0$ as $r \to 0^+$, where
$\operatorname{dist}(y, A) = \inf_{z \in A} |y - z|$. The result holds without the hypotheses
$n \ge 1$, that $u$ is Lipschitz and that $x \in A$: it holds for every set $A$ with density one
at $x$.

A specialization of `MathlibExt.MeasureTheory.tendsto_inv_mul_sSup_infDist_of_density_one`.

Source: [Juha Kinnunen, *Sobolev Spaces* (§3.4, proof of Lemma 3.39, (3.40) and the next two
displays, p. 83)][kinnunen2026sobolev] (not read; unverified); [Juha Kinnunen, *Real Analysis*
(§2.5, Definition 2.36, p. 53, density point; §1.1, Example 1.4, p. 3, Euclidean ball
volumes)][kinnunen2026real] (not read; unverified). -/
theorem tendsto_inv_mul_sSup_infDist_levelSet_of_lipschitz {n : ℕ} (_hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal} (_hu : LipschitzWith L u) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (_hx : u x = t)
    (hA : Tendsto (fun r : ℝ => volume ({z | u z = t} ∩ ball x r) / volume (ball x r))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ => r⁻¹ * sSup ((fun y => infDist y {z | u z = t}) '' ball x r))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_mul_sSup_infDist_of_density_one hA

end MathlibExt.MeasureTheory
