/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.NumberTheory.Farey
public import MathlibExt.NumberTheory.SmallestDenominator.FareyArea
import MathlibExt.NumberTheory.SmallestDenominator.FareyGrid
import MathlibExt.NumberTheory.SmallestDenominator.VisibleRiemann
import MathlibExt.NumberTheory.SmallestDenominator.LocalRows
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Analysis.SpecialFunctions.Dilog

/-!
# Smallest denominators in shrinking intervals

For `δ > 0`, let `q` be the smallest denominator of a rational in the open interval of length
`δ` centered at `x`. For all real `a`, `b`, `L` with `0 ≤ a ≤ b ≤ 1`, as `δ → 0⁺` the measure
of those `x ∈ [a, b]` with `log q + (log δ)/2 > L` tends to `b - a` times the integral of
`logSmallestDenominatorDensity` over `(L, ∞)`. This density is nonnegative and integrates to one
on `ℝ`.

## References

* [J. Marklof, *The Log Moments of Smallest Denominators* (Proposition 1 and equations
  (1.1)–(1.3))][marklof2024logmoments]
-/

open Filter Topology MeasureTheory

namespace MetaMathlibExt

@[expose] public section

/-- **Smallest denominator in an interval.** For real numbers $x$ and $\delta$, the smallest
denominator $q_{\min}(x, \delta)$ is the least positive integer $q$ for which there is an integer
$p$ with $|x - p/q| < \delta/2$, that is, with $p/q$ in the open interval
$(x - \delta/2, x + \delta/2)$. If there is no such $q$, which happens only when $\delta \le 0$,
then $q_{\min}(x, \delta) = 0$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
noncomputable def smallestDenominator (x δ : ℝ) : ℕ :=
  sInf {q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - p / q| < δ / 2}

/-- **Denominators of nearby rationals bound the smallest denominator.** Let $x$ and $\delta$ be
real numbers, let $q$ be a positive integer and let $p$ be an integer. If $|x - p/q| < \delta/2$,
then the smallest denominator satisfies $q_{\min}(x, \delta) \le q$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem smallestDenominator_le {x δ : ℝ} {q : ℕ} {p : ℤ} (hq : 0 < q)
    (hp : |x - p / q| < δ / 2) : smallestDenominator x δ ≤ q :=
  Nat.sInf_le ⟨hq, p, hp⟩

/-- **Every real number has arbitrarily close rationals.** For every real number $x$ and every
real $\delta > 0$ there are a positive integer $q$ and an integer $p$ with $|x - p/q| < \delta/2$.

Taking $q > 1/\delta$ and $p$ the integer nearest to $qx$ gives
$|x - p/q| \le 1/(2q) < \delta/2$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem exists_denominator_mem_window (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, |x - p / q| < δ / 2 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  refine ⟨q, by exact_mod_cast hq0, round (x * q), ?_⟩
  have h1 := abs_sub_round (x * q)
  have h2 : x - (round (x * q) : ℝ) / q = (x * q - round (x * q)) / q := by
    field_simp
  have h3 : 1 < q * δ := by
    rw [div_lt_iff₀ hδ] at hq
    linarith
  rw [h2, abs_div, abs_of_pos hq0, div_lt_iff₀ hq0]
  nlinarith

/-- **The smallest denominator is positive and attained.** For every real number $x$ and every
real $\delta > 0$, the smallest denominator $q = q_{\min}(x, \delta)$ is positive and there is an
integer $p$ with $|x - p/q| < \delta/2$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem smallestDenominator_spec (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < smallestDenominator x δ ∧
      ∃ p : ℤ, |x - p / smallestDenominator x δ| < δ / 2 :=
  Nat.sInf_mem (s := .ofPred _) (exists_denominator_mem_window x hδ)

/-- **Minimality of the smallest denominator.** Let $x$ and $\delta$ be real numbers and let $q$
be a positive integer with $q < q_{\min}(x, \delta)$, where $q_{\min}(x, \delta)$ is the smallest
denominator. Then there is no integer $p$ with $|x - p/q| < \delta/2$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem not_mem_window_of_lt_smallestDenominator {x δ : ℝ} {q : ℕ} (hq : 0 < q)
    (hlt : q < smallestDenominator x δ) (p : ℤ) : ¬ |x - p / q| < δ / 2 :=
  fun hp => absurd (smallestDenominator_le hq hp) (not_le.mpr hlt)

/-- **Wide intervals have smallest denominator one.** For every real number $x$ and every real
$\delta > 1$, the smallest denominator $q_{\min}(x, \delta)$ equals $1$.

The open interval $(x - \delta/2, x + \delta/2)$ has length greater than $1$, so it contains an
integer.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.1). -/
theorem smallestDenominator_eq_one {x δ : ℝ} (hδ : 1 < δ) : smallestDenominator x δ = 1 := by
  have hmem : (1 : ℕ) ∈ {q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - p / q| < δ / 2} := by
    refine ⟨one_pos, round x, ?_⟩
    have h := abs_sub_round x
    simp only [Nat.cast_one, div_one]
    linarith
  refine le_antisymm (Nat.sInf_le hmem) ?_
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rcases Nat.sInf_eq_zero.mp h0 with h | h
  · exact absurd h.1 (lt_irrefl 0)
  · rw [h] at hmem
    exact hmem

/-- **Density of the logarithmic smallest denominator.** The function $\eta_{\log}$ on the real
line is defined by $\eta_{\log}(s) = \frac{6}{\pi^2} e^{2s}$ for $s \le 0$, by
$\eta_{\log}(s) = \frac{6}{\pi^2}\left(-e^{2s} + 2 + 4s\right)$ for $0 < s \le \log 2$, and by
$$
\eta_{\log}(s) = \frac{6}{\pi^2}\left(-e^{2s} + 2 + 2e^{2s}\sqrt{\tfrac14 - e^{-2s}} -
4\log\left(\tfrac12 + \sqrt{\tfrac14 - e^{-2s}}\right)\right)
$$
for $s > \log 2$.

In the cited paper, $\eta_{\log}$ is the density of the limit law, as $\delta \to 0^+$, of
$\log q_{\min}(x, \delta) + \frac12 \log \delta$ for uniformly random $x$, where
$q_{\min}(x, \delta)$ is the smallest denominator of a rational in $(x - \delta/2, x + \delta/2)$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.3). -/
noncomputable def logSmallestDenominatorDensity (s : ℝ) : ℝ :=
  6 / Real.pi ^ 2 *
    if s ≤ 0 then Real.exp (2 * s)
    else if s ≤ Real.log 2 then -Real.exp (2 * s) + 2 + 4 * s
    else -Real.exp (2 * s) + 2 + 2 * Real.exp (2 * s) * Real.sqrt (1 / 4 - Real.exp (-2 * s)) -
      4 * Real.log (1 / 2 + Real.sqrt (1 / 4 - Real.exp (-2 * s)))

/-- **Value of the log smallest-denominator density at zero.** The density $\eta_{\log}$ of the
logarithmic smallest denominator satisfies $\eta_{\log}(0) = 6/\pi^2$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.3). -/
theorem logSmallestDenominatorDensity_zero : logSmallestDenominatorDensity 0 = 6 / Real.pi ^ 2 := by
  simp [logSmallestDenominatorDensity]

/-- **The log smallest-denominator density for nonpositive arguments.** For every real $s \le 0$,
the density $\eta_{\log}$ of the logarithmic smallest denominator satisfies
$\eta_{\log}(s) = \frac{6}{\pi^2} e^{2s}$.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Equation (1.3). -/
theorem logSmallestDenominatorDensity_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    logSmallestDenominatorDensity s = 6 / Real.pi ^ 2 * Real.exp (2 * s) := by
  simp [logSmallestDenominatorDensity, hs]

private theorem middleDensity_nonneg {s : ℝ} (hs : 0 ≤ s) (hs₂ : s ≤ Real.log 2) :
    0 ≤ -Real.exp (2 * s) + 2 + 4 * s := by
  have h₁ := Real.one_le_exp hs
  have h₂ := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp hs₂
  have hlog := Real.one_sub_inv_le_log_of_pos (Real.exp_pos s)
  rw [Real.log_exp] at hlog
  have hlin : Real.exp s - 1 ≤ s * Real.exp s := by
    calc
      _ = (1 - (Real.exp s)⁻¹) * Real.exp s := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
  have hexp : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
  rw [hexp]
  nlinarith [mul_nonneg (Real.exp_pos s).le (sub_nonneg.mpr h₂),
    mul_nonneg hs (sub_nonneg.mpr h₂)]

private theorem upperDensity_nonneg {s : ℝ} (hs : Real.log 2 ≤ s) :
    0 ≤ -Real.exp (2 * s) + 2 + 2 * Real.exp (2 * s) * Real.sqrt (1 / 4 - Real.exp (-2 * s)) -
      4 * Real.log (1 / 2 + Real.sqrt (1 / 4 - Real.exp (-2 * s))) := by
  have he : 4 ≤ Real.exp (2 * s) := by
    rw [two_mul, Real.exp_add]
    have hs' := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp hs
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hs']
  set E := Real.exp (2 * s)
  have hE : 0 < E := Real.exp_pos _
  rw [neg_mul, Real.exp_neg]
  set t := Real.sqrt (1 / 4 - E⁻¹)
  have hi : E⁻¹ ≤ 1 / 4 := by simpa only [one_div] using inv_anti₀ (by norm_num) he
  have ht : t ^ 2 = 1 / 4 - E⁻¹ := Real.sq_sqrt (sub_nonneg.mpr hi)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₁ : t ≤ 1 / 2 := by nlinarith [inv_pos.mpr hE, sq_nonneg (t - 1 / 2)]
  have hpos : 0 < 1 / 2 + t := by linarith
  have hprod : E * (1 / 2 - t) * (1 / 2 + t) = 1 := by
    calc
      _ = E * (1 / 4 - t ^ 2) := by ring
      _ = 1 := by rw [ht]; simpa using mul_inv_cancel₀ hE.ne'
  have hlog := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hpos) hpos.le
  apply (mul_nonneg_iff_of_pos_right hpos).mp
  nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]

/-- The logarithmic smallest-denominator density is nonnegative on each of its three regimes. -/
theorem logSmallestDenominatorDensity_nonneg (s : ℝ) : 0 ≤ logSmallestDenominatorDensity s := by
  unfold logSmallestDenominatorDensity
  apply mul_nonneg (by positivity)
  split_ifs with hs hs₂
  · exact (Real.exp_pos _).le
  · exact middleDensity_nonneg (le_of_not_ge hs) hs₂
  · exact upperDensity_nonneg (le_of_not_ge hs₂)

private theorem smallestDenominator_le_iff_rat {x δ : ℝ} (hδ : 0 < δ) {Q : ℕ} :
    smallestDenominator x δ ≤ Q ↔ ∃ r : ℚ, r.den ≤ Q ∧ |x - r| < δ / 2 := by
  constructor
  · intro hQ
    let q := smallestDenominator x δ
    obtain ⟨hq, p, hp⟩ := smallestDenominator_spec x hδ
    let r := Rat.divInt p q
    have hd : r.den ∣ q := by exact_mod_cast Rat.den_dvd p (q : ℤ)
    exact ⟨r, (Nat.le_of_dvd hq hd).trans hQ, by simpa only [r, Rat.cast_divInt, Int.cast_natCast]
      using hp⟩
  · rintro ⟨r, hQ, hr⟩
    exact (smallestDenominator_le r.pos (by simpa only [Rat.cast_def] using hr)).trans hQ

/-- Trimming half the window width from each end of a Farey gap leaves exactly the points
whose smallest denominator exceeds the order. -/
theorem setOf_smallestDenominator_gt_of_fareyNeighbor {Q : ℕ} {r t : ℚ}
    (h : Farey.IsFareyNeighbor Q r t) {δ : ℝ} (hδ : 0 < δ) :
    {x ∈ Set.Icc (r : ℝ) (t : ℝ) | Q < smallestDenominator x δ} =
      Set.Icc ((r : ℝ) + δ / 2) ((t : ℝ) - δ / 2) := by
  have hr := (Farey.mem_fareyFinset_iff Q r).mp h.1
  have ht := (Farey.mem_fareyFinset_iff Q t).mp h.2.1
  ext x
  change (x ∈ Set.Icc _ _ ∧ Q < _) ↔ _
  constructor
  · rintro ⟨⟨hrx, hxt⟩, hQ⟩
    have H (v : ℚ) (hv : v.den ≤ Q) : δ / 2 ≤ |x - v| := by
      by_contra! H
      exact hQ.not_ge ((smallestDenominator_le_iff_rat hδ).mpr ⟨v, hv, H⟩)
    have h₁ := H r hr.2.2
    have h₂ := H t ht.2.2
    rw [abs_of_nonneg (sub_nonneg.mpr hrx)] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr hxt)] at h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨by linarith, by linarith⟩, lt_of_not_ge ?_⟩
    intro hQ
    obtain ⟨v, hv, hxv⟩ := (smallestDenominator_le_iff_rat hδ).mp hQ
    obtain ⟨hxv₁, hxv₂⟩ := abs_lt.mp hxv
    have hrv : r < v := by exact_mod_cast (show (r : ℝ) < v by linarith)
    have hvt : v < t := by exact_mod_cast (show (v : ℝ) < t by linarith)
    exact h.2.2.2 v ((Farey.mem_fareyFinset_iff Q v).mpr
      ⟨hr.1.trans hrv.le, hvt.le.trans ht.2.1, hv⟩) ⟨hrv, hvt⟩

/-- The uncovered part of a Farey gap has length equal to the positive part of its length
minus the window width. -/
theorem volume_smallestDenominator_gt_of_fareyNeighbor {Q : ℕ} {r t : ℚ}
    (h : Farey.IsFareyNeighbor Q r t) {δ : ℝ} (hδ : 0 < δ) :
    (volume {x ∈ Set.Icc (r : ℝ) (t : ℝ) | Q < smallestDenominator x δ}).toReal =
      max (1 / ((r.den : ℝ) * t.den) - δ) 0 := by
  rw [setOf_smallestDenominator_gt_of_fareyNeighbor h hδ, Real.volume_Icc, ENNReal.toReal_ofReal']
  congr 1
  have hdet : (t.num : ℝ) * r.den = r.num * t.den + 1 := by exact_mod_cast h.det_eq_one
  have hr : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have ht : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  rw [Rat.cast_def, Rat.cast_def]
  field_simp
  linarith

private noncomputable def tailRoot (s : ℝ) : ℝ := 1 / 2 - Real.sqrt (1 / 4 - Real.exp (-2 * s))

private lemma exp_neg_two_lt_quarter {s : ℝ} (hs : Real.log 2 < s) : Real.exp (-2 * s) < 1 / 4 := by
  rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have he := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)).mp hs
  nlinarith [mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2) he]

private lemma tailRoot_props {s : ℝ} (hs : Real.log 2 < s) :
    0 < tailRoot s ∧ tailRoot s < 1 / 2 ∧ tailRoot s * (1 - tailRoot s) = Real.exp (-2 * s) := by
  have hp := sub_pos.mpr (exp_neg_two_lt_quarter hs)
  have ht := Real.sqrt_pos.mpr hp
  have ht₂ := Real.sq_sqrt hp.le
  unfold tailRoot
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith [Real.exp_pos (-2 * s), sq_nonneg (Real.sqrt (1 / 4 - Real.exp (-2 * s)) - 1 / 2)]
  · linarith only [ht₂]

private noncomputable def upperTailPrimitive (u : ℝ) : ℝ :=
  1 / (1 - u) - 1 + 2 * Real.log (1 - u) + 2 * Real.li2PowerSeries u - Real.log (1 - u) ^ 2

private lemma tailRoot_hasDerivAt {s : ℝ} (hs : Real.log 2 < s) :
    HasDerivAt tailRoot (-(tailRoot s * (1 - tailRoot s)) / (1 / 2 - tailRoot s)) s := by
  have hp := sub_pos.mpr (exp_neg_two_lt_quarter hs)
  have hd := (((((hasDerivAt_id' s).const_mul (-2)).exp).const_sub (1 / 4)).sqrt hp.ne').const_sub
    (1 / 2)
  apply hd.congr_deriv
  rw [(tailRoot_props hs).2.2]
  simp only [tailRoot, sub_sub_cancel, mul_one]
  ring

private lemma upperTailPrimitive_hasDerivAt {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    HasDerivAt upperTailPrimitive ((1 / (1 - u)) ^ 2 - 2 / (1 - u) -
      2 * Real.log (1 - u) / u + 2 * Real.log (1 - u) / (1 - u)) u := by
  have h₁ := (hasDerivAt_id' u).const_sub 1
  have hn := (sub_pos.mpr hu₁).ne'
  have hl := h₁.log hn
  have hd := Real.hasDerivAt_li2PowerSeries (by rwa [abs_of_pos hu]) hu.ne'
  have hi := (hasDerivAt_const u (1 : ℝ)).div h₁ hn
  apply (((hi.sub_const 1).add (hl.const_mul 2)).add (hd.const_mul 2) |>.sub (hl.pow 2)).congr_deriv
  field_simp [hn, hu.ne']
  ring

private lemma density_upper_eq {s : ℝ} (hs : Real.log 2 < s) :
    logSmallestDenominatorDensity s = 6 / Real.pi ^ 2 * (2 - 2 / (1 - tailRoot s) -
      4 * Real.log (1 - tailRoot s)) := by
  have h₀ : 0 < s := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hs
  rw [logSmallestDenominatorDensity, ite_eq_right h₀.not_ge, ite_eq_right hs.not_ge]
  congr 1
  have hroot : 1 - tailRoot s = 1 / 2 + Real.sqrt (1 / 4 - Real.exp (-2 * s)) := by
    unfold tailRoot
    ring
  have hex : Real.exp (2 * s) * (tailRoot s * (1 - tailRoot s)) = 1 := by
    rw [(tailRoot_props hs).2.2, ← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero]
  have hn : 1 - tailRoot s ≠ 0 := by linarith [(tailRoot_props hs).2.1]
  have hmul : Real.exp (2 * s) * tailRoot s = 1 / (1 - tailRoot s) := by
    rw [eq_div_iff hn, mul_assoc, hex]
  rw [← hroot, show 2 / (1 - tailRoot s) = 2 * (1 / (1 - tailRoot s)) by ring, ← hmul]
  unfold tailRoot
  ring

private noncomputable def tailAntideriv (s : ℝ) : ℝ :=
  -(6 / Real.pi ^ 2) * upperTailPrimitive (tailRoot s)

private lemma tailAntideriv_deriv {s : ℝ} (hs : Real.log 2 < s) :
    HasDerivAt tailAntideriv (logSmallestDenominatorDensity s) s := by
  obtain ⟨hu, hu₂, _⟩ := tailRoot_props hs
  have hu₁ : tailRoot s < 1 := by linarith
  have hd := ((upperTailPrimitive_hasDerivAt hu hu₁).comp s (tailRoot_hasDerivAt hs)).const_mul
    (-(6 / Real.pi ^ 2))
  apply hd.congr_deriv
  rw [density_upper_eq hs]
  set u := tailRoot s
  have hn : 1 - u * 2 ≠ 0 := by linarith
  have hn' : 1 - 2 * u ≠ 0 := by linarith
  field_simp [hu.ne', (sub_pos.mpr hu₁).ne', (sub_pos.mpr hu₂).ne', hn, hn']
  ring

private lemma tailRoot_log_two : tailRoot (Real.log 2) = 1 / 2 := by
  norm_num [tailRoot, neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log]

private lemma upperTailPrimitive_continuousAt {u : ℝ} (hu : -1 < u) (hu₁ : u < 1) :
    ContinuousAt upperTailPrimitive u := by
  have hd := Real.continuousOn_li2PowerSeries.continuousAt (Icc_mem_nhds hu hu₁)
  have hn := (sub_pos.mpr hu₁).ne'
  unfold upperTailPrimitive
  fun_prop (disch := assumption)

private lemma tailAntideriv_continuousAt : ContinuousAt tailAntideriv (Real.log 2) := by
  have hd := upperTailPrimitive_continuousAt (u := tailRoot (Real.log 2))
    (by rw [tailRoot_log_two]; norm_num) (by rw [tailRoot_log_two]; norm_num)
  have hr : Continuous tailRoot := by unfold tailRoot; fun_prop
  exact (hd.comp hr.continuousAt).const_mul _

private lemma tailAntideriv_tendsto : Tendsto tailAntideriv atTop (𝓝 0) := by
  have he : Tendsto (fun s : ℝ => Real.exp (-2 * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2
      tendsto_id)
  have hr : Tendsto tailRoot atTop (𝓝 0) := by
    have H := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub he).sqrt
    have H' := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub H
    rw [sub_zero, show Real.sqrt (1 / 4) = 1 / 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num)
      (by norm_num)).mpr (by norm_num), sub_self] at H'
    exact H'
  have H := ((upperTailPrimitive_continuousAt (u := 0) (by norm_num) (by norm_num)).tendsto.comp hr)
  have H' := (tendsto_const_nhds (x := -(6 / Real.pi ^ 2))).mul H
  have hzero : upperTailPrimitive 0 = 0 := by simp [upperTailPrimitive, Real.li2PowerSeries_zero]
  rw [hzero, mul_zero] at H'
  exact H'

private noncomputable def middleDensity (s : ℝ) : ℝ :=
  6 / Real.pi ^ 2 * (-Real.exp (2 * s) + 2 + 4 * s)

private lemma density_middle_eq {s : ℝ} (hs : s ∈ Set.Ioc 0 (Real.log 2)) :
    logSmallestDenominatorDensity s = middleDensity s := by
  rw [logSmallestDenominatorDensity, ite_eq_right hs.1.not_ge, ite_eq_left hs.2, middleDensity]

private lemma middle_integral : (∫ s in Set.Ioc 0 (Real.log 2), logSmallestDenominatorDensity s) =
    6 / Real.pi ^ 2 * (-3 / 2 + 2 * Real.log 2 + 2 * Real.log 2 ^ 2) := by
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => density_middle_eq hs),
    ← intervalIntegral.integral_of_le h₂]
  let F (s : ℝ) := 6 / Real.pi ^ 2 * (-Real.exp (2 * s) / 2 + 2 * s + 2 * s ^ 2)
  have hd (s : ℝ) : HasDerivAt F (middleDensity s) s := by
    have hx := (hasDerivAt_id' s).const_mul 2
    have H := (((hx.exp.neg.div_const 2).add hx).add (((hasDerivAt_id' s).pow 2).const_mul 2))
    apply (H.const_mul (6 / Real.pi ^ 2)).congr_deriv
    unfold middleDensity
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous middleDensity by unfold middleDensity; fun_prop).intervalIntegrable ..)]
  simp only [F, two_mul (Real.log 2), Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    mul_zero, Real.exp_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  ring

private lemma upper_integral : (∫ s in Set.Ioi (Real.log 2), logSmallestDenominatorDensity s) =
    6 / Real.pi ^ 2 * (1 - 2 * Real.log 2 + Real.pi ^ 2 / 6 - 2 * Real.log 2 ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg tailAntideriv_continuousAt.continuousWithinAt
    (fun _ hs => tailAntideriv_deriv hs) (fun s _ => logSmallestDenominatorDensity_nonneg s)
    tailAntideriv_tendsto, tailAntideriv, tailRoot_log_two, upperTailPrimitive]
  have H := Real.li2PowerSeries_reflection (z := 1 / 2) (by constructor <;> norm_num)
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hl : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [he, hl] at H ⊢
  suffices 2 * Real.li2PowerSeries (1 / 2) = Real.pi ^ 2 / 6 - Real.log 2 ^ 2 by
    rw [this]
    ring
  linarith

/-- The density of the logarithmic smallest denominator has total mass one. -/
theorem integral_logSmallestDenominatorDensity : ∫ s, logSmallestDenominatorDensity s = 1 := by
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have low : Set.EqOn logSmallestDenominatorDensity (fun s => 6 / Real.pi ^ 2 * Real.exp (2 * s))
      (Set.Iic 0) := fun _ hs => logSmallestDenominatorDensity_of_nonpos hs
  have h₁ : IntegrableOn logSmallestDenominatorDensity (Set.Iic 0) :=
    (integrableOn_congr_fun low measurableSet_Iic).mpr
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).const_mul _)
  have hmid : IntegrableOn logSmallestDenominatorDensity (Set.Ioc 0 (Real.log 2)) :=
    (integrableOn_congr_fun (fun _ hs => density_middle_eq hs) measurableSet_Ioc).mpr
      ((show Continuous middleDensity by unfold middleDensity; fun_prop).intervalIntegrable ..).1
  have h₃ := integrableOn_Ioi_deriv_of_nonneg tailAntideriv_continuousAt.continuousWithinAt
    (fun _ hs => tailAntideriv_deriv hs) (fun s _ => logSmallestDenominatorDensity_nonneg s)
    tailAntideriv_tendsto
  have hu := Set.Iic_union_Ioc_eq_Iic h₂
  have h₁₂ := h₁.union hmid
  rw [hu] at h₁₂
  rw [← intervalIntegral.integral_Iic_add_Ioi h₁₂ h₃, ← hu, setIntegral_union (by grind)
    measurableSet_Ioc h₁ hmid, setIntegral_congr_fun measurableSet_Iic (fun s hs => low hs),
    integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2), middle_integral,
    upper_integral, mul_zero, Real.exp_zero]
  field_simp [Real.pi_ne_zero]
  ring

private lemma exists_farey_gap {Q : ℕ} (hQ : 0 < Q) {x δ : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hδ : 0 < δ) (hlarge : Q < smallestDenominator x δ) :
    ∃ r t : ℚ, Farey.IsFareyNeighbor Q r t ∧ x ∈ Set.Icc (r : ℝ) (t : ℝ) := by
  classical
  let S := (Farey.fareyFinset Q).filter (fun v : ℚ => (v : ℝ) ≤ x)
  let T := (Farey.fareyFinset Q).filter (fun v : ℚ => x ≤ (v : ℝ))
  have h₁ : 1 ≤ Q := by omega
  have hS : S.Nonempty := ⟨0, by simpa [S, hx.1] using h₁⟩
  have hT : T.Nonempty := ⟨1, by simpa [T, hx.2] using h₁⟩
  let r := S.max' hS
  let t := T.min' hT
  obtain ⟨hr, hrx⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  obtain ⟨ht, hxt⟩ := Finset.mem_filter.mp (T.min'_mem hT)
  have hrx' : (r : ℝ) < x := lt_of_le_of_ne hrx (fun he => hlarge.not_ge
    ((smallestDenominator_le_iff_rat hδ).mpr ⟨r, ((Farey.mem_fareyFinset_iff Q r).mp hr).2.2,
      by rw [he, sub_self, abs_zero]; positivity⟩))
  refine ⟨r, t, ⟨hr, ht, by exact_mod_cast hrx'.trans_le hxt, ?_⟩, hrx, hxt⟩
  rintro v hv ⟨hrv, hvt⟩
  rcases le_total (v : ℝ) x with hvx | hxv
  · exact hrv.not_ge (S.le_max' v (Finset.mem_filter.mpr ⟨hv, hvx⟩))
  · exact hvt.not_ge (T.min'_le v (Finset.mem_filter.mpr ⟨hv, hxv⟩))

private lemma farey_gap_unique {Q : ℕ} {u v : ℚ × ℚ} {x : ℝ}
    (hu : Farey.IsFareyNeighbor Q u.1 u.2) (hv : Farey.IsFareyNeighbor Q v.1 v.2)
    (hxu : x ∈ Set.Ioo (u.1 : ℝ) (u.2 : ℝ)) (hxv : x ∈ Set.Ioo (v.1 : ℝ) (v.2 : ℝ)) :
    u = v := by
  have hcross : v.1 < u.2 := by exact_mod_cast hxv.1.trans hxu.2
  have hcross' : u.1 < v.2 := by exact_mod_cast hxu.1.trans hxv.2
  apply Prod.ext
  · exact le_antisymm (le_of_not_gt fun H => hv.2.2.2 _ hu.1 ⟨H, hcross'⟩)
      (le_of_not_gt fun H => hu.2.2.2 _ hv.1 ⟨H, hcross⟩)
  · exact le_antisymm (le_of_not_gt fun H => hu.2.2.2 _ hv.2.1 ⟨hcross', H⟩)
      (le_of_not_gt fun H => hv.2.2.2 _ hu.2.1 ⟨hcross, H⟩)

open scoped Classical in
/-- On a subinterval of the unit interval, the volume of the superlevel set is the sum of
the lengths of the trimmed Farey gaps clipped to that subinterval. -/
theorem volume_smallestDenominator_gt_eq_sum {Q : ℕ} (hQ : 0 < Q) {δ a b : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume {x ∈ Set.Icc a b | Q < smallestDenominator x δ}).toReal =
      ∑ e ∈ ((Farey.fareyFinset Q) ×ˢ (Farey.fareyFinset Q)).filter
        (fun e => Farey.IsFareyNeighbor Q e.1 e.2),
        max (min b ((e.2 : ℝ) - δ / 2) - max a ((e.1 : ℝ) + δ / 2)) 0 := by
  let E := ((Farey.fareyFinset Q) ×ˢ (Farey.fareyFinset Q)).filter
    (fun e => Farey.IsFareyNeighbor Q e.1 e.2)
  let I (e : ℚ × ℚ) := Set.Icc a b ∩ Set.Icc ((e.1 : ℝ) + δ / 2) ((e.2 : ℝ) - δ / 2)
  have hE {e : ℚ × ℚ} : e ∈ E ↔ Farey.IsFareyNeighbor Q e.1 e.2 :=
    ⟨fun he => (Finset.mem_filter.mp he).2, fun he => Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨he.1, he.2.1⟩, he⟩⟩
  have heq : {x ∈ Set.Icc a b | Q < smallestDenominator x δ} = ⋃ e ∈ E, I e := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, I]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨r, t, h, hxt⟩ := exists_farey_gap hQ ⟨ha.trans hx.1, hx.2.trans hb⟩ hδ hlt
      refine ⟨(r, t), hE.mpr h, hx, ?_⟩
      rw [← setOf_smallestDenominator_gt_of_fareyNeighbor h hδ]
      exact ⟨hxt, hlt⟩
    · rintro ⟨e, he, hx, ht⟩
      rw [← setOf_smallestDenominator_gt_of_fareyNeighbor (hE.mp he) hδ] at ht
      exact ⟨hx, ht.2⟩
  have inside {e : ℚ × ℚ} {x : ℝ} (hx : x ∈ I e) : x ∈ Set.Ioo (e.1 : ℝ) (e.2 : ℝ) :=
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hd : (↑E : Set (ℚ × ℚ)).PairwiseDisjoint I := fun u hu v hv hne =>
    Set.disjoint_left.mpr fun _ h₁ h₂ => hne (farey_gap_unique (hE.mp hu) (hE.mp hv)
      (inside h₁) (inside h₂))
  rw [heq]
  change volume.real _ = _
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)
    (fun _ _ => measure_ne_top_of_subset Set.inter_subset_left measure_Icc_lt_top.ne)]
  simp only [I, Set.Icc_inter_Icc, Real.volume_real_Icc, E]

/-- The logarithmic threshold corresponds to the integer Farey order obtained by rounding down. -/
theorem log_smallestDenominator_gt_iff {x L δ : ℝ} (hδ : 0 < δ) :
    L - Real.log δ / 2 < Real.log (smallestDenominator x δ) ↔
      ⌊Real.exp L / Real.sqrt δ⌋₊ < smallestDenominator x δ := by
  have hq : 0 < (smallestDenominator x δ : ℝ) := by
    exact_mod_cast (smallestDenominator_spec x hδ).1
  rw [Real.lt_log_iff_exp_lt hq, Real.exp_sub, Real.exp_half, Real.exp_log hδ,
    Nat.floor_lt (by positivity)]

/-- Each density value is a constant multiple of the corresponding hyperbola section. -/
theorem logSmallestDenominatorDensity_eq_area (s : ℝ) :
    logSmallestDenominatorDensity s = 6 / Real.pi ^ 2 *
      (2 * Real.exp (2 * s) * Farey.hyperbolaArea (Real.exp (-2 * s))) := by
  have he : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by
    rw [← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero]
  by_cases hs : s ≤ 0
  · rw [logSmallestDenominatorDensity_of_nonpos hs,
      Farey.hyperbolaArea_of_one_le (Real.one_le_exp (by linarith))]
    ring
  by_cases h₂ : s ≤ Real.log 2
  · have ht : 1 / 4 ≤ Real.exp (-2 * s) := by
      rw [neg_mul, Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _),
        two_mul, Real.exp_add]
      have hu := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp h₂
      nlinarith [mul_self_le_mul_self (Real.exp_pos s).le hu]
    rw [density_middle_eq (show s ∈ Set.Ioc 0 (Real.log 2) from ⟨lt_of_not_ge hs, h₂⟩),
      middleDensity, Farey.hyperbolaArea_middle ht (Real.exp_le_one_iff.mpr (by linarith)),
      Real.log_exp]
    congr 1
    linear_combination (-2 - 4 * s) * he
  · obtain ⟨hu, hu', hroot⟩ := tailRoot_props (lt_of_not_ge h₂)
    rw [density_upper_eq (lt_of_not_ge h₂), Farey.hyperbolaArea_small hu hu'.le hroot.symm]
    congr 1
    have hn : 1 - tailRoot s ≠ 0 := by linarith
    have hpr : Real.exp (2 * s) * tailRoot s = 1 / (1 - tailRoot s) := by
      rw [eq_div_iff hn, mul_assoc, hroot, he]
    linear_combination -2 * he + 4 * Real.log (1 - tailRoot s) * he + 2 * hpr

private noncomputable def layer (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 * p.2 ≤ Real.exp (-2 * s) then 2 * Real.exp (2 * s) else 0

private lemma layer_measurable : Measurable (Function.uncurry layer) := by
  change Measurable (fun z : ℝ × ℝ × ℝ => if z.2.1 * z.2.2 ≤ Real.exp (-2 * z.1) then _ else _)
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) <;> fun_prop

private lemma layer_nonneg (s : ℝ) (p : ℝ × ℝ) : 0 ≤ layer s p := by
  unfold layer
  split <;> positivity

private lemma layer_eq_indicator (s : ℝ) : layer s =
    {p : ℝ × ℝ | p.1 * p.2 ≤ Real.exp (-2 * s)}.indicator (fun _ => 2 * Real.exp (2 * s)) := by
  classical
  ext p
  simp only [layer, Set.indicator, Set.mem_ofPred_eq]

private lemma layer_integral (s : ℝ) :
    ∫ p in Farey.denominatorTriangle, layer s p =
      2 * Real.exp (2 * s) * Farey.hyperbolaArea (Real.exp (-2 * s)) := by
  rw [layer_eq_indicator, integral_indicator_const _
      (measurableSet_le (by fun_prop) measurable_const),
    measureReal_restrict_apply (measurableSet_le (by fun_prop) measurable_const), Set.inter_comm,
    Farey.volume_denominatorTriangle_below, smul_eq_mul, mul_comm]

private lemma layer_as_ray {p : ℝ × ℝ} (hp : p ∈ Farey.denominatorTriangle) :
    ∃ b : ℝ, Real.exp (2 * b) = 1 / (p.1 * p.2) ∧
      (fun s => layer s p) = (Set.Iic b).indicator (fun s => 2 * Real.exp (2 * s)) := by
  have hz : 0 < p.1 * p.2 := mul_pos hp.1.1 (by linarith [hp.1.2, hp.2.1])
  let b := -Real.log (p.1 * p.2) / 2
  have hcut (s : ℝ) : p.1 * p.2 ≤ Real.exp (-2 * s) ↔ s ≤ b := by
    rw [← Real.log_le_iff_le_exp hz]
    dsimp [b]
    constructor <;> intro h <;> linarith
  have he : Real.exp (2 * b) = 1 / (p.1 * p.2) := by
    rw [show 2 * b = -Real.log (p.1 * p.2) by dsimp [b]; ring, Real.exp_neg, Real.exp_log hz,
      one_div]
  have hfun : (fun s => layer s p) = (Set.Iic b).indicator (fun s => 2 * Real.exp (2 * s)) := by
    ext s
    simp only [layer, hcut, Set.indicator, Set.mem_Iic]
  exact ⟨b, he, hfun⟩

private lemma integral_layer_fixed {p : ℝ × ℝ} (hp : p ∈ Farey.denominatorTriangle) (L : ℝ) :
    ∫ s in Set.Ioi L, layer s p = max (1 / (p.1 * p.2) - Real.exp (2 * L)) 0 := by
  obtain ⟨b, he, hfun⟩ := layer_as_ray hp
  rw [hfun, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, ← he]
  rcases le_total L b with hl | hl
  · rw [max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      ← intervalIntegral.integral_of_le hl]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (2 * s))
    · intro s _
      apply ((hasDerivAt_id' s).const_mul 2 |>.exp).congr_deriv
      ring
    · exact (by fun_prop : Continuous (fun s : ℝ => 2 * Real.exp (2 * s))).intervalIntegrable ..
  · rw [Set.Ioc_eq_empty_of_le hl, setIntegral_empty,
      max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]

private lemma density_integrable : Integrable logSmallestDenominatorDensity := by
  by_contra h
  have H := integral_logSmallestDenominatorDensity
  rw [integral_undef h] at H
  norm_num at H

private lemma integral_density_layers (S : Set ℝ) :
    ∫ s in S, logSmallestDenominatorDensity s = 6 / Real.pi ^ 2 *
      ∫ p in Farey.denominatorTriangle, ∫ s in S, layer s p := by
  let c : ℝ := 6 / Real.pi ^ 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hrow (s : ℝ) : logSmallestDenominatorDensity s =
      c * ∫ p in Farey.denominatorTriangle, layer s p := by
    rw [layer_integral, logSmallestDenominatorDensity_eq_area]
  have hi := density_integrable
  have hj : Integrable (Function.uncurry layer)
      ((volume.restrict S).prod (volume.restrict Farey.denominatorTriangle)) := by
    apply (integrable_prod_iff layer_measurable.aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro s
      change IntegrableOn (layer s) Farey.denominatorTriangle
      rw [layer_eq_indicator]
      exact (integrableOn_const Farey.denominatorTriangle_measure_ne_top).indicator
        (measurableSet_le (by fun_prop) measurable_const)
    · apply (hi.integrableOn.const_mul c⁻¹).congr
      apply Filter.Eventually.of_forall
      intro s
      simp only [Function.uncurry, Real.norm_of_nonneg (layer_nonneg _ _), hrow s,
        inv_mul_cancel_left₀ hc]
  calc
    _ = ∫ s in S, c * ∫ p in Farey.denominatorTriangle, layer s p := by
      exact integral_congr_ae (Filter.Eventually.of_forall hrow)
    _ = c * ∫ p in Farey.denominatorTriangle, ∫ s in S, layer s p := by
      rw [integral_const_mul, integral_integral_swap hj]

/-- The density tail equals the positive-part gap integral over the Farey triangle. -/
theorem integral_Ioi_logSmallestDenominatorDensity (L : ℝ) :
    ∫ s in Set.Ioi L, logSmallestDenominatorDensity s = 6 / Real.pi ^ 2 *
      ∫ p in Farey.denominatorTriangle, max (1 / (p.1 * p.2) - Real.exp (2 * L)) 0 := by
  rw [integral_density_layers]
  congr 1
  exact setIntegral_congr_fun Farey.measurableSet_denominatorTriangle fun _ hp =>
    integral_layer_fixed hp L

private lemma integral_Iic_layer_fixed {p : ℝ × ℝ} (hp : p ∈ Farey.denominatorTriangle) (L : ℝ) :
    ∫ s in Set.Iic L, layer s p = min (Real.exp (2 * L)) (1 / (p.1 * p.2)) := by
  obtain ⟨b, he, hfun⟩ := layer_as_ray hp
  rw [hfun, setIntegral_indicator measurableSet_Iic, Set.Iic_inter_Iic, integral_const_mul,
    integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 2), ← he]
  rcases le_total L b with h | h
  · rw [inf_eq_left.mpr h, min_eq_left (Real.exp_le_exp.mpr (by linarith))]; ring
  · rw [inf_eq_right.mpr h, min_eq_right (Real.exp_le_exp.mpr (by linarith))]; ring

private lemma integral_Iic_density (L : ℝ) :
    ∫ s in Set.Iic L, logSmallestDenominatorDensity s = 6 / Real.pi ^ 2 *
      ∫ p in Farey.denominatorTriangle, min (Real.exp (2 * L)) (1 / (p.1 * p.2)) := by
  rw [integral_density_layers]
  congr 1
  exact setIntegral_congr_fun Farey.measurableSet_denominatorTriangle fun _ hp =>
    integral_Iic_layer_fixed hp L

private noncomputable def coveredWeight (E : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 1 < p.1 + p.2 then min E (max (1 / (p.1 * p.2)) 0) else 0

private lemma coveredWeight_bound {E : ℝ} (hE : 0 ≤ E) (p : ℝ × ℝ) : ‖coveredWeight E p‖ ≤ E := by
  unfold coveredWeight
  split
  · rw [Real.norm_of_nonneg (le_min hE (le_max_right _ _))]
    exact min_le_left _ _
  · simpa using hE

private lemma coveredWeight_measurable (E : ℝ) : Measurable (coveredWeight E) := by
  unfold coveredWeight
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    <;> fun_prop

local notation "μ₁" => (volume.restrict (Set.Ioc (0 : ℝ) 1))

private lemma coveredWeight_ae_continuous (E : ℝ) :
    ∀ᵐ p ∂(Measure.prod μ₁ μ₁), ContinuousAt (coveredWeight E) p := by
  have hmem : ∀ᵐ p ∂(Measure.prod μ₁ μ₁), p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hline : ∀ᵐ p : ℝ × ℝ ∂(Measure.prod μ₁ μ₁), p.1 + p.2 ≠ 1 := by
    apply (Measure.ae_prod_iff_ae_ae ((isClosed_eq (continuous_fst.add continuous_snd)
      (continuous_const (y := (1 : ℝ)))).isOpen_compl.measurableSet)).mpr
    apply Filter.Eventually.of_forall
    intro x
    have hh : ∀ᵐ y : ℝ ∂volume, y ≠ 1 - x := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (1 - x) :
        volume ({1 - x} : Set ℝ) = 0)
    filter_upwards [ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) 1) hh] with y hy
    exact fun h => hy (by change x + y = 1 at h; linarith)
  filter_upwards [hmem, hline] with p hp hne
  have hdiv : p.1 * p.2 ≠ 0 := (mul_pos hp.1.1 hp.2.1).ne'
  rcases lt_or_gt_of_ne hne with h | h
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.add continuous_snd).continuousAt.eventually_lt
      (g := fun _ => 1) continuousAt_const h] with q hq
    change q.1 + q.2 < 1 at hq
    simp [coveredWeight, hq.not_gt]
  · have H : ContinuousAt (fun q : ℝ × ℝ => min E (max (1 / (q.1 * q.2)) 0)) p := by fun_prop
    apply H.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt
      (continuous_fst.add continuous_snd).continuousAt h] with q hq
    change 1 < q.1 + q.2 at hq
    simp [coveredWeight, hq]

private lemma coveredWeight_integral (E : ℝ) :
    ∫ p, coveredWeight E p ∂(Measure.prod μ₁ μ₁) =
      ∫ p in Farey.denominatorTriangle, min E (1 / (p.1 * p.2)) := by
  let D := {p : ℝ × ℝ | 1 < p.1 + p.2}
  have hm : MeasurableSet D := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have he : (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) ∩ D = Farey.denominatorTriangle := by
    ext p
    change ((0 < p.1 ∧ p.1 ≤ 1) ∧ 0 < p.2 ∧ p.2 ≤ 1) ∧ 1 < p.1 + p.2 ↔
      (0 < p.1 ∧ p.1 ≤ 1) ∧ 1 - p.1 < p.2 ∧ p.2 ≤ 1
    grind
  have hg : coveredWeight E = D.indicator (fun p => min E (max (1 / (p.1 * p.2)) 0)) := rfl
  rw [hg, Measure.prod_restrict, setIntegral_indicator hm, he, ← Measure.volume_eq_prod]
  apply setIntegral_congr_fun Farey.measurableSet_denominatorTriangle
  intro p hp
  change min E (max _ 0) = min E _
  rw [max_eq_left (by apply one_div_nonneg.mpr; exact mul_nonneg hp.1.1.le (by
    linarith [hp.1.2, hp.2.1]))]

private lemma visible_covered_limit (L : ℝ) :
    Tendsto (Farey.visibleGridSum (coveredWeight (Real.exp (2 * L)))) atTop
      (𝓝 (∫ s in Set.Iic L, logSmallestDenominatorDensity s)) := by
  rw [integral_Iic_density, ← coveredWeight_integral]
  exact Farey.tendsto_visibleGridSum (coveredWeight_measurable _)
    (coveredWeight_bound (Real.exp_pos _).le) (coveredWeight_ae_continuous _)

private lemma finite_covered_grid {Q : ℕ} (hQ : 0 < Q) (δ : ℝ) :
    (∑ e ∈ Farey.edges Q, min δ (1 / ((e.1.den : ℝ) * e.2.den))) =
      Farey.visibleGridSum (coveredWeight ((Q : ℝ) ^ 2 * δ)) Q := by
  rw [Farey.sum_edges_den Q (fun i j => min δ (1 / ((i : ℝ) * j))), Farey.visibleGridSum,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hi₀, _⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj₀, _⟩ := Finset.mem_Ioc.mp hj
  have hn : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi₀
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj₀
  have hsum : 1 < (i : ℝ) / Q + j / Q ↔ Q < i + j := by
    rw [← add_div, lt_div_iff₀ hn, one_mul]
    exact_mod_cast Iff.rfl
  by_cases hc : i.Coprime j
  · rw [ite_eq_left hc]
    by_cases ht : Q < i + j
    · rw [ite_eq_left ⟨hc, ht⟩, coveredWeight, ite_eq_left (hsum.mpr ht),
        max_eq_left (by positivity), ← min_div_div_right (sq_nonneg (Q : ℝ))]
      congr 1 <;> field_simp
    · rw [ite_eq_right (fun h => ht h.2), coveredWeight, ite_eq_right (fun h => ht (hsum.mp h)),
        zero_div]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1), zero_div]

private lemma unit_volume_eq_grid {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) :
    (volume {x ∈ Set.Icc (0 : ℝ) 1 | Q < smallestDenominator x δ}).toReal =
      1 - Farey.visibleGridSum (coveredWeight ((Q : ℝ) ^ 2 * δ)) Q := by
  classical
  rw [volume_smallestDenominator_gt_eq_sum hQ hδ le_rfl le_rfl, ← finite_covered_grid hQ]
  conv_rhs => lhs; rw [← Farey.sum_edge_width hQ]
  rw [← Finset.sum_sub_distrib]
  change (∑ e ∈ Farey.edges Q, _) = _
  apply Finset.sum_congr rfl
  intro e he
  have h := (Finset.mem_filter.mp he).2
  change Farey.IsFareyNeighbor Q e.1 e.2 at h
  have ha : (0 : ℝ) ≤ e.1 := by exact_mod_cast ((Farey.mem_fareyFinset_iff Q e.1).mp h.1).1
  have hb : (e.2 : ℝ) ≤ 1 := by exact_mod_cast ((Farey.mem_fareyFinset_iff Q e.2).mp h.2.1).2.1
  rw [min_eq_right (by linarith : (e.2 : ℝ) - δ / 2 ≤ 1),
    max_eq_right (by linarith : 0 ≤ (e.1 : ℝ) + δ / 2), ← h.real_width]
  rcases le_total δ ((e.2 : ℝ) - e.1) with hle | hle
  · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
  · rw [min_eq_right hle, max_eq_right (by linarith)]; ring

private lemma grid_param_bound (Q : ℕ) (A B : ℝ) :
    |Farey.visibleGridSum (coveredWeight A) Q - Farey.visibleGridSum (coveredWeight B) Q| ≤
      |A - B| := by
  have hpt (p : ℝ × ℝ) : |coveredWeight A p - coveredWeight B p| ≤ |A - B| := by
    by_cases h : 1 < p.1 + p.2
    · simpa [coveredWeight, h] using abs_min_sub_min_le_max A (max (1 / (p.1 * p.2)) 0)
        B (max (1 / (p.1 * p.2)) 0)
    · simp [coveredWeight, h]
  rcases Q.eq_zero_or_pos with rfl | hQ
  · simp [Farey.visibleGridSum]
  have hn : (0 : ℝ) < Q := by exact_mod_cast hQ
  unfold Farey.visibleGridSum
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (Q : ℝ)), div_le_iff₀ (sq_pos_of_pos hn),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ioc 0 Q, ∑ _j ∈ Finset.Ioc 0 Q, |A - B| := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      by_cases hc : i.Coprime j
      · simpa only [ite_eq_left hc] using hpt ((i : ℝ) / Q, (j : ℝ) / Q)
      · simp [hc]
    _ = _ := by simp [pow_two, mul_comm, mul_left_comm]

private lemma threshold_tendsto (L : ℝ) :
    Tendsto (fun δ : ℝ => Real.exp L / Real.sqrt δ) (𝓝[>] 0) atTop := by
  have hr₀ := (Real.continuous_sqrt.tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hr₀)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ using Real.sqrt_pos.mpr hδ)
  simpa only [Function.comp_def, div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp hr).const_mul_atTop (Real.exp_pos L)

private lemma floor_threshold_limit (L : ℝ) :
    Tendsto (fun δ : ℝ => (⌊Real.exp L / Real.sqrt δ⌋₊ : ℝ) ^ 2 * δ)
      (𝓝[>] 0) (𝓝 (Real.exp (2 * L))) := by
  have H := (tendsto_nat_floor_div_atTop.comp (threshold_tendsto L)).pow 2
  have H' := H.mul_const (Real.exp L ^ 2)
  rw [one_pow, one_mul] at H'
  rw [show Real.exp (2 * L) = Real.exp L ^ 2 by rw [two_mul, Real.exp_add, sq]]
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hs := (Real.sqrt_pos.mpr hδ).ne'
  dsimp only [Function.comp_apply]
  rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hδ.le]
  field_simp [(Real.exp_pos L).ne']

/-- On the whole unit interval there is no restriction on the location of a Farey gap, so
convergence follows from the coprime grid sum alone. -/
theorem tendsto_volume_log_smallestDenominator_gt_unit (L : ℝ) :
    Tendsto (fun δ => (volume {x ∈ Set.Icc (0 : ℝ) 1 |
      L - Real.log δ / 2 < Real.log (smallestDenominator x δ)}).toReal) (𝓝[>] 0)
      (𝓝 (∫ s in Set.Ioi L, logSmallestDenominatorDensity s)) := by
  let Q (δ : ℝ) := ⌊Real.exp L / Real.sqrt δ⌋₊
  have hQ : Tendsto Q (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp (threshold_tendsto L)
  let E := Real.exp (2 * L)
  have hfixed := (visible_covered_limit L).comp hQ
  have hvar : Tendsto (fun δ => Farey.visibleGridSum (coveredWeight ((Q δ : ℝ) ^ 2 * δ)) (Q δ))
      (𝓝[>] 0) (𝓝 (∫ s in Set.Iic L, logSmallestDenominatorDensity s)) := by
    apply hfixed.congr_dist
    apply squeeze_zero' (.of_forall fun δ => dist_nonneg)
      (.of_forall fun δ => grid_param_bound (Q δ) E ((Q δ : ℝ) ^ 2 * δ))
    simpa only [E, Q, sub_self, abs_zero] using
      ((tendsto_const_nhds (x := E)).sub (floor_threshold_limit L)).abs
  have H := hvar.const_sub 1
  have hmass := intervalIntegral.integral_Iic_add_Ioi (b := L) density_integrable.integrableOn
    density_integrable.integrableOn
  rw [integral_logSmallestDenominatorDensity] at hmass
  rw [show (1 - ∫ s in Set.Iic L, logSmallestDenominatorDensity s) =
    ∫ s in Set.Ioi L, logSmallestDenominatorDensity s by linarith only [hmass]] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin, hQ.eventually (eventually_ge_atTop 1)] with δ hδ hn
  rw [← unit_volume_eq_grid (show 0 < Q δ by omega) hδ]
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, log_smallestDenominator_gt_iff hδ, Q]

private lemma local_volume_error {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hδ : 0 < δ) {Q : ℕ} (hQ : 0 < Q) :
    |(volume {x ∈ Set.Icc a b | Q < smallestDenominator x δ}).toReal -
        (b - a) * (volume {x ∈ Set.Icc (0 : ℝ) 1 | Q < smallestDenominator x δ}).toReal| ≤
      2 / Q + δ * Farey.totalRowError Q := by
  classical
  rw [volume_smallestDenominator_gt_eq_sum hQ hδ ha hb, unit_volume_eq_grid hQ hδ,
    ← finite_covered_grid hQ δ]
  let G := ∑ e ∈ Farey.edges Q, max (min b ((e.2 : ℝ) - δ / 2) - max a ((e.1 : ℝ) + δ / 2)) 0
  let S := ∑ e ∈ Farey.edges Q, min δ (1 / ((e.1.den : ℝ) * e.2.den))
  let A := ∑ e ∈ Farey.edges Q, if (e.1 : ℝ) ∈ Set.Ico a b then
    min δ (1 / ((e.1.den : ℝ) * e.2.den)) else 0
  change |G - (b - a) * (1 - S)| ≤ _
  have h₁ : |G - ((b - a) - A)| ≤ 2 / Q := Farey.clipped_gap_error hQ ha hab hb hδ.le
  have h₂ : |A - (b - a) * S| ≤ δ * Farey.totalRowError Q :=
    Farey.abs_sum_leftCovered_sub ha hab hb hδ.le Q
  rw [show G - (b - a) * (1 - S) = (G - ((b - a) - A)) - (A - (b - a) * S) by ring]
  exact (abs_sub ..).trans (add_le_add h₁ h₂)

/-- **Limit law of the smallest denominator.** For real $x$ and $\delta > 0$ let
$q_{\min}(x, \delta)$ be the smallest positive integer $q$ such that some rational $p/q$ lies in
the open interval $(x - \delta/2, x + \delta/2)$, and let $\eta_{\log}$ be the log smallest
denominator density. Then $\eta_{\log}$ is a probability density on $\mathbb{R}$:
$\eta_{\log}(s) \ge 0$ for every real $s$ and $\int_{-\infty}^{\infty} \eta_{\log}(s) \, ds = 1$.
Moreover, for all real numbers $a$, $b$, $L$ with $0 \le a \le b \le 1$, as $\delta \to 0^+$ the
Lebesgue measure of $\{x \in [a, b] : \log q_{\min}(x, \delta) > L - \tfrac12 \log \delta\}$
tends to $(b - a) \int_L^\infty \eta_{\log}(s) \, ds$.

The interval is taken closed; its endpoints do not affect the measures.

Source: Jens Marklof, *The Log Moments of Smallest Denominators*, INTEGERS 24
(2024), Article A55, Proposition 1 (`integers-2024-A55-prop-1`). -/
public theorem tendsto_volume_log_smallestDenominator_gt (a b L : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    (∀ s, 0 ≤ logSmallestDenominatorDensity s) ∧ ∫ s, logSmallestDenominatorDensity s = 1 ∧
      Tendsto (fun δ => (volume {x ∈ Set.Icc a b |
          L - Real.log δ / 2 < Real.log (smallestDenominator x δ)}).toReal)
        (𝓝[>] 0) (𝓝 ((b - a) * ∫ s in Set.Ioi L, logSmallestDenominatorDensity s)) := by
  refine ⟨logSmallestDenominatorDensity_nonneg, integral_logSmallestDenominatorDensity, ?_⟩
  let Q (δ : ℝ) := ⌊Real.exp L / Real.sqrt δ⌋₊
  have hQ : Tendsto Q (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp (threshold_tendsto L)
  have hQ' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hQ
  have he : Tendsto (fun δ => δ * Farey.totalRowError (Q δ)) (𝓝[>] 0) (𝓝 0) := by
    have H := (floor_threshold_limit L).mul (Farey.tendsto_totalRowError_div_sq.comp hQ)
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hQ.eventually (eventually_ge_atTop 1)] with δ hn
    have hn' : (Q δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q δ ≠ 0)
    change (Q δ : ℝ) ^ 2 * δ * (Farey.totalRowError (Q δ) / (Q δ : ℝ) ^ 2) = _
    field_simp
  have herr : Tendsto (fun δ : ℝ => 2 / (Q δ : ℝ) + δ * Farey.totalRowError (Q δ))
      (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_const_nhds.div_atTop hQ').add he
  apply ((tendsto_volume_log_smallestDenominator_gt_unit L).const_mul (b - a)).congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ herr
  filter_upwards [self_mem_nhdsWithin, hQ.eventually (eventually_ge_atTop 1)] with δ hδ hn
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [log_smallestDenominator_gt_iff hδ, Q] using
    local_volume_error ha hab hb hδ (show 0 < Q δ by omega)

end

end MetaMathlibExt
