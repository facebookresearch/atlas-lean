/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The final-size equation of an epidemic with fixed dose resistance

For a reproduction number $\mathcal R_0 \ge 0$, a resistance $m$ and an initial cumulative force of
infection $w > m$, the final-size equation $z = \mathcal R_0 f(z - m) + w$ with $f(y) = 1 - e^{-y}$
has a unique solution $z > m$. As a function of $w$ the solution is continuous and concave, it
exceeds $w$ by about $\mathcal R_0$ for large $w$, and as $w$ decreases to $m$ it tends to $m$ when
$\mathcal R_0 \le 1$ and to $m + x$ when $\mathcal R_0 > 1$, where $x$ is the positive root of
$x = \mathcal R_0 f(x)$.

* `finalSize_root`: these properties of the solution of the final-size equation.
-/

public section

open Set Filter Topology
open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted (doseResponse)

namespace Domains.Biology.Epidemiology.FixedResistanceFinalSize

/-- The final-size map `g(z) = z - R f(z - m)`; the final-size equation is `g(z) = w`. -/
private noncomputable def g (R m z : ℝ) : ℝ := z - R * doseResponse (z - m)

private lemma g_eq (R m z : ℝ) : g R m z = z - R + R * Real.exp (m - z) := by
  unfold g doseResponse
  rw [show -(z - m) = m - z by ring]
  ring

private lemma g_self (R m : ℝ) : g R m m = m := by
  rw [g_eq, sub_self, Real.exp_zero]
  ring

private lemma continuous_g (R m : ℝ) : Continuous (g R m) := by
  have : g R m = fun z => z - R + R * Real.exp (m - z) := funext (g_eq R m)
  rw [this]
  fun_prop

/-- Convexity of the final-size map for `R ≥ 0`. -/
private lemma g_convex {R m : ℝ} (hR : 0 ≤ R) {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : g R m (a * u + b * v) ≤ a * g R m u + b * g R m v := by
  have h := convexOn_exp.2 (mem_univ (m - u)) (mem_univ (m - v)) ha hb hab
  simp only [smul_eq_mul] at h
  have hexp : Real.exp (m - (a * u + b * v)) = Real.exp (a * (m - u) + b * (m - v)) := by
    congr 1
    linear_combination (-m) * hab
  rw [g_eq, g_eq, g_eq, hexp]
  nlinarith [mul_le_mul_of_nonneg_left h hR]

/-- Strict convexity of the final-size map for `R > 0`. -/
private lemma g_strictConvex {R m : ℝ} (hR : 0 < R) {u v a b : ℝ} (huv : u ≠ v) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    g R m (a * u + b * v) < a * g R m u + b * g R m v := by
  have h := strictConvexOn_exp.2 (mem_univ (m - u)) (mem_univ (m - v))
    (fun h => huv (by linarith)) ha hb hab
  simp only [smul_eq_mul] at h
  have hexp : Real.exp (m - (a * u + b * v)) = Real.exp (a * (m - u) + b * (m - v)) := by
    congr 1
    linear_combination (-m) * hab
  rw [g_eq, g_eq, g_eq, hexp]
  nlinarith [mul_lt_mul_of_pos_left h hR]

/-- The chord from `(m, m)`: for `m < z₁ < z₂`, `g z₁ - m ≤ (z₁ - m) / (z₂ - m) * (g z₂ - m)`. -/
private lemma g_chord {R m : ℝ} (hR : 0 ≤ R) {z₁ z₂ : ℝ} (h₁ : m < z₁) (h₁₂ : z₁ < z₂) :
    g R m z₁ - m ≤ (z₁ - m) / (z₂ - m) * (g R m z₂ - m) := by
  have hd : 0 < z₂ - m := by linarith
  set b := (z₁ - m) / (z₂ - m) with hb
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hb1 : b ≤ 1 := (div_le_one hd).2 (by linarith)
  have hz : (1 - b) * m + b * z₂ = z₁ := by
    rw [hb]; field_simp; ring
  have h := g_convex (m := m) hR (u := m) (v := z₂) (sub_nonneg.2 hb1) hb0 (by ring)
  rw [hz, g_self] at h
  nlinarith

/-- The final-size map increases strictly past a point above the diagonal level `m`. -/
private lemma g_lt_of_lt {R m : ℝ} (hR : 0 ≤ R) {z₁ z₂ : ℝ} (h₁ : m < z₁) (h₁₂ : z₁ < z₂)
    (hg : m < g R m z₁) : g R m z₁ < g R m z₂ := by
  have hc := g_chord hR h₁ h₁₂
  have hd : 0 < z₂ - m := by linarith
  have hb1 : (z₁ - m) / (z₂ - m) < 1 := (div_lt_one hd).2 (by linarith)
  have hb0 : 0 < (z₁ - m) / (z₂ - m) := div_pos (by linarith) hd
  by_contra hle
  push Not at hle
  nlinarith

/-- **Solutions of the final-size equation with fixed dose resistance.** Let $f(y) = 1 - e^{-y}$,
let $\mathcal R_0 \ge 0$ and let $m$ be a real number, the resistance. Then:

1. for every $w > m$ the final-size equation $z = \mathcal R_0 f(z - m) + w$ has exactly one
   solution $z > m$;
2. let $\Phi$ be a function with $\Phi(w) > m$ and $\Phi(w) = \mathcal R_0 f(\Phi(w) - m) + w$ for
   every $w > m$, so that $\Phi(w)$ is that solution. Then $\Phi$ is continuous and concave on
   $(m, \infty)$, and $\Phi(w) - w \to \mathcal R_0$ as $w \to \infty$;
3. if $\mathcal R_0 \le 1$, then $\Phi(w) \to m$, and $S_0 e^{-\Phi(w)} \to S_0 e^{-m}$ for every
   real $S_0$, as $w$ decreases to $m$;
4. if $\mathcal R_0 > 1$, the equation $x = \mathcal R_0 f(x)$ has exactly one solution $x > 0$, and
   for this $x$: $\Phi(w) \ge m + x$ and $S_0 e^{-\Phi(w)} \le S_0 e^{-(m + x)}$ for every $w > m$
   and every $S_0 \ge 0$, and $\Phi(w) \to m + x$ as $w$ decreases to $m$.

For the epidemic with fixed dose resistance $m$, the page identifies $\Phi(w)$ with the limit
$J^\infty$ of the cumulative force of infection, for $w = J_0^\infty$, and $S_0 e^{-\Phi(w)}$ with
the final size $S^\infty$ of the susceptibles. Stating these properties for every solution $\Phi$
of the final-size equation, for every real $m$, is introduced here.

Source: as stated on the repository page [Double threshold for the final size of an epidemic with
fixed dose
resistance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/separable-heterogeneity-in-kermack-mckendrick-models/epidemics-with-dose-threshold-resistance/double-threshold-final-size-with-fixed-resistance.md),
which credits [J. Ponce and H. R. Thieme, *A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)* (Theorems 3.2 and
3.3)][ponceThieme2026kermack] (not read; unverified). -/
theorem finalSize_root {R m : ℝ} (hR : 0 ≤ R) :
    (∀ w, m < w → ∃! z, m < z ∧ z = R * doseResponse (z - m) + w) ∧
    (1 < R → ∃! x, 0 < x ∧ x = R * doseResponse x) ∧
    ∀ Φ : ℝ → ℝ, (∀ w, m < w → m < Φ w ∧ Φ w = R * doseResponse (Φ w - m) + w) →
      ContinuousOn Φ (Ioi m) ∧ ConcaveOn ℝ (Ioi m) Φ ∧
      Tendsto (fun w => Φ w - w) atTop (𝓝 R) ∧
      (R ≤ 1 → Tendsto Φ (𝓝[>] m) (𝓝 m) ∧ ∀ S₀ : ℝ,
        Tendsto (fun w => S₀ * Real.exp (-Φ w)) (𝓝[>] m) (𝓝 (S₀ * Real.exp (-m)))) ∧
      (1 < R → ∀ x, 0 < x → x = R * doseResponse x →
          (∀ w, m < w → m + x ≤ Φ w ∧
            ∀ S₀ : ℝ, 0 ≤ S₀ → S₀ * Real.exp (-Φ w) ≤ S₀ * Real.exp (-(m + x))) ∧
          Tendsto Φ (𝓝[>] m) (𝓝 (m + x))) := by
  -- the equation is `g z = w`
  have heq : ∀ z w, (z = R * doseResponse (z - m) + w ↔ g R m z = w) := fun z w => by
    unfold g; constructor <;> intro h <;> linarith
  -- uniqueness of solutions above `m`
  have huniq : ∀ z₁ z₂, m < z₁ → m < z₂ → m < g R m z₁ → g R m z₁ = g R m z₂ → z₁ = z₂ := by
    intro z₁ z₂ h₁ h₂ hg h
    rcases lt_trichotomy z₁ z₂ with h' | h' | h'
    · exact absurd h (g_lt_of_lt hR h₁ h' hg).ne
    · exact h'
    · exact absurd h.symm (g_lt_of_lt hR h₂ h' (h ▸ hg)).ne
  -- the root equation is `g R 0 x = 0`
  have heq0 : ∀ x, (x = R * doseResponse x ↔ g R 0 x = 0) := fun x => by
    unfold g; rw [sub_zero]; constructor <;> intro h <;> linarith
  have hexist : 1 < R → ∃ x, 0 < x ∧ x = R * doseResponse x := by
    intro hR1
    have hR0 : 0 < R := by linarith
    have hlog : 0 < Real.log R := Real.log_pos hR1
    have hlo : g R 0 (Real.log R) ≤ 0 := by
      rw [g_eq, zero_sub, Real.exp_neg, Real.exp_log hR0]
      have := Real.log_lt_sub_one_of_pos hR0 hR1.ne'
      field_simp
      nlinarith
    have hhi : 0 ≤ g R 0 R := by
      rw [g_eq]; nlinarith [Real.exp_pos (0 - R)]
    have hle : Real.log R ≤ R := by linarith [Real.log_lt_sub_one_of_pos hR0 hR1.ne']
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hle (continuous_g R 0).continuousOn
      ⟨hlo, hhi⟩
    exact ⟨x, lt_of_lt_of_le hlog hx.1, (heq0 x).2 hgx⟩
  -- below a positive root, `g R 0 ≤ 0`; above it, `g R 0 > 0`
  have hneg : ∀ x, 0 < x → g R 0 x = 0 → ∀ y, 0 < y → y ≤ x → g R 0 y ≤ 0 := by
    intro x hx hgx y hy hyx
    rcases hyx.eq_or_lt with h | h
    · rw [h, hgx]
    · have := g_chord (m := 0) hR hy h
      rw [hgx] at this
      simpa using this
  have hpos : 0 < R → ∀ x, 0 < x → g R 0 x = 0 → ∀ y, x < y → 0 < g R 0 y := by
    intro hR0 x hx hgx y hxy
    have hy : 0 < y := lt_trans hx hxy
    set b := x / y with hb
    have hb0 : 0 < b := div_pos hx hy
    have hb1 : b < 1 := (div_lt_one hy).2 hxy
    have hcomb : (1 - b) * 0 + b * y = x := by rw [hb]; field_simp; ring
    have h := g_strictConvex (m := 0) hR0 (u := 0) (v := y) hy.ne (a := 1 - b) (b := b)
      (by linarith) hb0 (by ring)
    rw [hcomb, hgx, g_self] at h
    nlinarith
  refine ⟨fun w hw => ?_, fun hR1 => ?_, fun Φ hΦ => ?_⟩
  · -- existence by the intermediate value theorem on `[w, w + R]`
    have hlo : g R m w ≤ w := by
      have hd : 0 ≤ doseResponse (w - m) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
      unfold g; nlinarith [hd]
    have hhi : w ≤ g R m (w + R) := by
      rw [g_eq]; nlinarith [Real.exp_pos (m - (w + R))]
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc (le_add_of_nonneg_right hR)
      (continuous_g R m).continuousOn ⟨hlo, hhi⟩
    refine ⟨z, ⟨by linarith [hz.1], (heq z w).2 hgz⟩, fun z' hz' => ?_⟩
    have hg' := (heq z' w).1 hz'.2
    exact huniq z' z hz'.1 (by linarith [hz.1]) (by rw [hg']; exact hw) (hg'.trans hgz.symm)
  · obtain ⟨x, hx, hxeq⟩ := hexist hR1
    have hR0 : 0 < R := by linarith
    refine ⟨x, ⟨hx, hxeq⟩, fun y ⟨hy, hyeq⟩ => ?_⟩
    have hgx := (heq0 x).1 hxeq
    have hgy := (heq0 y).1 hyeq
    rcases lt_trichotomy y x with h | h | h
    · exact absurd hgx (hpos hR0 y hy hgy x h).ne'
    · exact h
    · exact absurd hgy (hpos hR0 x hx hgx y h).ne'
  have hg : ∀ w, m < w → g R m (Φ w) = w := fun w hw => (heq _ _).1 (hΦ w hw).2
  have hΦm : ∀ w, m < w → m < Φ w := fun w hw => (hΦ w hw).1
  -- `Φ` is strictly increasing
  have hmono : StrictMonoOn Φ (Ioi m) := by
    intro w₁ hw₁ w₂ hw₂ h12
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with h | h
    · have := congrArg (g R m) h
      rw [hg w₁ hw₁, hg w₂ hw₂] at this
      exact absurd this h12.ne'
    · have := g_lt_of_lt hR (hΦm w₂ hw₂) h (by rw [hg w₂ hw₂]; exact hw₂)
      rw [hg w₁ hw₁, hg w₂ hw₂] at this
      exact absurd h12 (not_lt.2 this.le)
  -- the image of `(m, ∞)` is the open set `U = {z > m | g z > m}`
  set U : Set ℝ := Ioi m ∩ g R m ⁻¹' Ioi m with hUdef
  have hUopen : IsOpen U := isOpen_Ioi.inter (isOpen_Ioi.preimage (continuous_g R m))
  have hΦU : ∀ w, m < w → Φ w ∈ U := fun w hw =>
    ⟨hΦm w hw, by simp only [mem_preimage, mem_Ioi]; rw [hg w hw]; exact hw⟩
  have himage : Φ '' Ioi m = U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hΦU w hw
    · rintro ⟨hz, hgz⟩
      refine ⟨g R m z, hgz, ?_⟩
      exact huniq _ _ (hΦm _ hgz) hz (by rw [hg _ hgz]; exact hgz) (by rw [hg _ hgz])
  -- `U` is an upper set above `m`
  have hUup : ∀ z z', z' ∈ U → z' ≤ z → z ∈ U := by
    intro z z' hz' hle
    rcases hle.eq_or_lt with h | h
    · exact h ▸ hz'
    · exact ⟨lt_trans hz'.1 h, lt_trans hz'.2 (g_lt_of_lt hR hz'.1 h hz'.2)⟩
  -- if `z ∈ U` and `w < g z`, then `Φ w < z`
  have hbelow : ∀ z, z ∈ U → ∀ w, m < w → w < g R m z → Φ w < z := by
    intro z hz w hw hwz
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with h | h
    · rw [h, hg w hw] at hwz; exact lt_irrefl _ hwz
    · have := g_lt_of_lt hR hz.1 h hz.2
      rw [hg w hw] at this
      exact lt_asymm hwz this
  refine ⟨fun w hw => ?_, ?_, ?_, fun hR1 => ?_, fun hR1 => ?_⟩
  · -- continuity
    exact (continuousAt_of_monotoneOn_of_image_mem_nhds hmono.monotoneOn (Ioi_mem_nhds hw)
      (by rw [himage]; exact hUopen.mem_nhds (hΦU w hw))).continuousWithinAt
  · -- concavity
    refine ⟨convex_Ioi m, fun w₁ hw₁ w₂ hw₂ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hw : m < a * w₁ + b * w₂ := by
      simpa [smul_eq_mul] using convex_Ioi m hw₁ hw₂ ha hb hab
    set z := a * Φ w₁ + b * Φ w₂ with hz
    have hzU : z ∈ U := by
      rcases le_total (Φ w₁) (Φ w₂) with h | h
      · have e : z - Φ w₁ = b * (Φ w₂ - Φ w₁) := by rw [hz]; linear_combination (Φ w₁) * hab
        exact hUup z (Φ w₁) (hΦU w₁ hw₁) (by nlinarith [mul_nonneg hb (sub_nonneg.2 h)])
      · have e : z - Φ w₂ = a * (Φ w₁ - Φ w₂) := by rw [hz]; linear_combination (Φ w₂) * hab
        exact hUup z (Φ w₂) (hΦU w₂ hw₂) (by nlinarith [mul_nonneg ha (sub_nonneg.2 h)])
    have hgz : g R m z ≤ g R m (Φ (a * w₁ + b * w₂)) := by
      rw [hg _ hw]
      calc g R m z ≤ a * g R m (Φ w₁) + b * g R m (Φ w₂) := g_convex hR ha hb hab
        _ = a * w₁ + b * w₂ := by rw [hg w₁ hw₁, hg w₂ hw₂]
    by_contra hlt
    push Not at hlt
    have := g_lt_of_lt hR (hΦm _ hw) hlt (by rw [hg _ hw]; exact hw)
    linarith
  · -- `Φ w - w → R`
    have h1 : Tendsto (fun w => Φ w - m) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-m) tendsto_id)
      filter_upwards [eventually_gt_atTop m] with w hw
      have : 0 ≤ doseResponse (Φ w - m) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hΦm w hw]))
      have h2 := (hΦ w hw).2
      simp only [id]
      nlinarith
    have h2 : Tendsto (fun w => R * (1 - Real.exp (-(Φ w - m)))) atTop (𝓝 (R * (1 - 0))) :=
      (tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1)).const_mul R
    rw [sub_zero, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop m] with w hw
    have h3 := (hΦ w hw).2
    unfold doseResponse at h3
    linarith
  · -- `R ≤ 1`: `Φ w → m` as `w ↓ m`
    have hlim : Tendsto Φ (𝓝[>] m) (𝓝 m) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact lt_trans ha (hΦm w hw)
      · have hbU : b ∈ U := by
          refine ⟨hb, ?_⟩
          simp only [mem_preimage, mem_Ioi]
          unfold g
          have h1 : doseResponse (b - m) < b - m := by
            unfold doseResponse; linarith [Real.add_one_lt_exp (x := -(b - m)) (by linarith)]
          have h2 : 0 ≤ doseResponse (b - m) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
          nlinarith
        filter_upwards [Ioo_mem_nhdsGT hbU.2] with w hw
        exact hbelow b hbU w hw.1 hw.2
    refine ⟨hlim, fun S₀ => ?_⟩
    exact ((Real.continuous_exp.tendsto _).comp hlim.neg).const_mul S₀
  · -- `R > 1`
    intro x hx hxeq
    have hgx := (heq0 x).1 hxeq
    -- `Φ w > m + x`
    have habove : ∀ w, m < w → m + x < Φ w := by
      intro w hw
      by_contra hle
      push Not at hle
      have hy : 0 < Φ w - m := by linarith [hΦm w hw]
      have h := hneg x hx hgx (Φ w - m) hy (by linarith)
      have hshift : g R m (Φ w) - m = g R 0 (Φ w - m) := by
        unfold g; rw [sub_zero]; ring
      rw [hg w hw] at hshift
      linarith
    refine ⟨fun w hw => ⟨(habove w hw).le, fun S₀ hS₀ => ?_⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [habove w hw])) hS₀
    · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact lt_trans ha (habove w hw)
      · have hbU : b ∈ U := by
          refine ⟨mem_Ioi.2 (by linarith), ?_⟩
          simp only [mem_preimage, mem_Ioi]
          have h := hpos (by linarith) x hx hgx (b - m) (by linarith)
          have hshift : g R m b - m = g R 0 (b - m) := by
            unfold g; rw [sub_zero]; ring
          linarith
        filter_upwards [Ioo_mem_nhdsGT hbU.2] with w hw
        exact hbelow b hbU w hw.1 hw.2

end Domains.Biology.Epidemiology.FixedResistanceFinalSize
