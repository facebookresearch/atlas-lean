/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ChopFeasibility
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The shift step of Lemma 8 of Jin, Lu, Qi, Tang and Xiao

Lemma 8 of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*
(arXiv:1811.00763v1, §4; proof in Appendix C.3, Algorithm 4) replaces the special buyer's curve
`r₀(0)(1 - q)` by `1 - q` and removes, from each other buyer `i`, the quantiles `[0, z_i]`. Here
one such removal is formalized for one buyer, with the cut `z` supplied by the caller.

For the refusal comparison the buyer's curve `r` is continuous and concave on `[0, 1]` with
`r(0) ≥ 0`, nondecreasing on `[0, a]` for `0 < a < 1`, and linear from `(a, r(a))` to `(1, 0)`.
In the paper `a` is the monopoly quantile `q_i` and Algorithm 4 chooses `z_i`; here `a` and
`z ∈ [0, a]` are supplied. The shifted curve `shift r a z` is `r(q + z) - r(z)` on
`[0, a - z]` and the chord to `(1, 0)` after (Algorithm 4, the definition of the transformed curve
`r̄ᵢ`; Figure 8); the mass `r(z)` goes to the special buyer. For mass `b ≥ 0` its curve `b(1 - q)`
gives refusal probability `p/(p + b)` at `p > 0` (`sellQuantile_equalRevenue`). Its expected
receipt is `p b/(p + b)`, not the constant revenue of a classical equal-revenue Pareto law.

* `shift_eq_of_le`, `shift_eq_of_ge`, `shift_zero`, `concaveOn_shift`, `continuousOn_shift`: the
  shifted curve is a continuous concave revenue curve with value `0` at `0`. At `z = 0` it is
  the chop of `RevenueCurveTransform` (`shift_cut_zero`); at `z = a` it vanishes on `[0, 1]`.
* `shift_feasible`: one step of the source's induction ((20) and (21) in Case II of Analysis
  III). At a price `p > 0` at which `z` still sells (`p z ≤ r(z)`), and under the linear-case
  premise `r(a) - s - r(z) ≤ p (a - z)`, the product of the special buyer's and this buyer's
  refusal probabilities does not decrease when `r` is shifted and `r(z)` is added to the special
  mass `s`. For independent value laws this product is the probability neither buyer accepts the
  price; a tie is a sale. The linear premise holds at `z = a`. When `r(a) - s ≤ a`, as under
  the hypotheses of `lemma29`, `p ≥ 1` and `p z ≤ r(z)` also imply that premise.
* `lemma29`: Lemma 29 of the source, `r(a) - s ≤ a`, from a scalar form of feasibility at the
  price `r(a)/a` and `s ≥ 1/2`.
* `virtualQuantile_shift_le`: the inclusive upper tail `Pr[Φ ≥ x]` of the virtual value does not
  increase for `x > 0`; the paper's fact (c) of Analysis II prints the CDF order `D̄ᵢ ≥ Dᵢ`.

Only the two-buyer comparison at one price and these curve facts are proved here. The choice of
the cuts `z_i` and of `θ` in Algorithm 4, the induction over all buyers, feasibility for all
prices and the comparison of optimal revenues in Lemma 8 are not.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ} {a z : ℝ}

/-- **The curve after the cut, frozen after `a`.**
`shiftFreeze r a z q = r(min(q + z, a)) - r(z)`. -/
noncomputable def shiftFreeze (r : ℝ → ℝ) (a z q : ℝ) : ℝ := r (min (q + z) a) - r z

/-- **The shifted curve.** `shift r a z` removes the quantiles `[0, z]` from `r` and tailors the
rest at `a - z`. When `r` is concave on `[0, 1]` and nondecreasing on `[0, a]`, `a < 1` and
`0 ≤ z ≤ a`, it is `r(q + z) - r(z)` on `[0, a - z]` and the chord from `(a - z, r(a) - r(z))` to
`(1, 0)` after (`shift_eq_of_le`, `shift_eq_of_ge`).

In the paper this curve is buyer `i`'s, `a = qᵢ` is its monopoly quantile and `z = zᵢ` is the
cut chosen by Algorithm 4 (the definition of the transformed curve `r̄ᵢ`, Figure 8). Here `a` and
`z` are any numbers meeting the hypotheses, so `a` need not be a monopoly quantile.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, the
definition of the transformed curve `r̄ᵢ` (Figure 8). -/
noncomputable def shift (r : ℝ → ℝ) (a z : ℝ) : ℝ → ℝ := tailor (shiftFreeze r a z) (a - z)

section Shape

variable (hr : ConcaveOn ℝ (Icc 0 1) r) (ha1 : a < 1) (hz0 : 0 ≤ z) (hza : z ≤ a)
  (hmono : MonotoneOn r (Icc 0 a))
include hr ha1 hz0 hza hmono

private lemma concaveOn_shiftFreeze : ConcaveOn ℝ (Icc 0 1) (shiftFreeze r a z) := by
  refine ConcaveOn.sub (f := fun q => r (min (q + z) a)) ?_ (convexOn_const (r z) (convex_Icc 0 1))
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have hxa : min (x + z) a ∈ Icc (0 : ℝ) a := ⟨le_min (by linarith [hx.1]) (hz0.trans hza),
    min_le_right _ _⟩
  have hya : min (y + z) a ∈ Icc (0 : ℝ) a := ⟨le_min (by linarith [hy.1]) (hz0.trans hza),
    min_le_right _ _⟩
  have hcomb : s * min (x + z) a + t * min (y + z) a ∈ Icc (0 : ℝ) a :=
    ⟨by nlinarith [hxa.1, hya.1], by nlinarith [hxa.2, hya.2]⟩
  have hle : s * min (x + z) a + t * min (y + z) a ≤ min (s * x + t * y + z) a := by
    refine le_min ?_ hcomb.2
    have : s * x + t * y + z = s * (x + z) + t * (y + z) := by rw [mul_add, mul_add]; nlinarith
    rw [this]; nlinarith [min_le_left (x + z) a, min_le_left (y + z) a]
  have hmin : min (s * x + t * y + z) a ∈ Icc (0 : ℝ) a :=
    ⟨le_min (by nlinarith [hx.1, hy.1]) (hz0.trans hza), min_le_right _ _⟩
  have h1 := hmono hcomb hmin hle
  have h2 := hr.2 (⟨hxa.1, hxa.2.trans ha1.le⟩ : min (x + z) a ∈ Icc (0 : ℝ) 1)
    (⟨hya.1, hya.2.trans ha1.le⟩ : min (y + z) a ∈ Icc (0 : ℝ) 1) hs ht hst
  simp only [smul_eq_mul] at h2
  linarith

omit hr in
private lemma shiftFreeze_one_nonneg : 0 ≤ shiftFreeze r a z 1 := by
  simp only [shiftFreeze, min_eq_right (by linarith : a ≤ 1 + z)]
  linarith [hmono ⟨hz0, hza⟩ ⟨hz0.trans hza, le_rfl⟩ hza]

/-- **The shifted curve is concave.** If `r` is concave on `[0, 1]`, nondecreasing on `[0, a]`,
`a < 1` and `0 ≤ z ≤ a`, then `shift r a z` is concave on `[0, 1]`.

Algorithm 4 uses the buyer's monopoly quantile `a = qᵢ` and chooses `z = zᵢ`. The concavity
statement here also applies to supplied cutoffs and cuts satisfying the displayed hypotheses.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, the
definition of `r̄ᵢ` (Figure 8). -/
theorem concaveOn_shift : ConcaveOn ℝ (Icc 0 1) (shift r a z) :=
  concaveOn_tailor (concaveOn_shiftFreeze hr ha1 hz0 hza hmono) _

/-- **Before the kink.** If `r` is concave on `[0, 1]` and
nondecreasing on `[0, a]`, `a < 1` and `0 ≤ z ≤ a`, then
`shift r a z q = r(q + z) - r(z)` for `0 ≤ q ≤ a - z`.

For buyer `i`'s monopoly quantile `a = qᵢ` and the cut `z = zᵢ` chosen by Algorithm 4, this is
the translated branch of `r̄ᵢ` on `[0, q̄ᵢ]`, where `q̄ᵢ = qᵢ - zᵢ`. The formula here applies
to every supplied pair `a, z` satisfying the hypotheses.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, the
definition of `r̄ᵢ` (Figure 8). -/
theorem shift_eq_of_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ a - z) :
    shift r a z q = r (q + z) - r z := by
  unfold shift
  rw [tailor_eq_of_le (concaveOn_shiftFreeze hr ha1 hz0 hza hmono)
    (shiftFreeze_one_nonneg ha1 hz0 hza hmono) (by linarith) hq0 hq]
  simp [shiftFreeze, min_eq_left (by linarith : q + z ≤ a)]

/-- **After the kink.** If `r` is concave on `[0, 1]` and
nondecreasing on `[0, a]`, `a < 1` and `0 ≤ z ≤ a`, then
`shift r a z q = (r(a) - r(z))(1 - q)/(1 - (a - z))` for `a - z ≤ q ≤ 1`.

For buyer `i`'s monopoly quantile `a = qᵢ` and the cut `z = zᵢ` chosen by Algorithm 4, the
paper defines the chord on `(q̄ᵢ, 1]`, where `q̄ᵢ = qᵢ - zᵢ`. The formula here includes the
kink `q = a - z` and applies to every supplied pair `a, z` satisfying the hypotheses.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, the
definition of `r̄ᵢ` (Figure 8). -/
theorem shift_eq_of_ge {q : ℝ} (hq : a - z ≤ q) (hq1 : q ≤ 1) :
    shift r a z q = (r a - r z) * (1 - q) / (1 - (a - z)) := by
  unfold shift
  rw [tailor_eq_of_ge (concaveOn_shiftFreeze hr ha1 hz0 hza hmono)
    (shiftFreeze_one_nonneg ha1 hz0 hza hmono) (by linarith) (by linarith) hq hq1]
  simp [chord, shiftFreeze]

/-- **The shifted curve starts at `0`.** If `r` is concave on `[0, 1]` and
nondecreasing on `[0, a]`, `a < 1` and `0 ≤ z ≤ a`, then
`shift r a z 0 = 0`.

For the monopoly quantile `a = qᵢ` and cut `z = zᵢ` chosen by Algorithm 4, this is the equality
`r̄ᵢ(0) = 0` in Analysis II(b). Here the zero value holds for every supplied `a, z` satisfying
the hypotheses.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, fact (b) of Analysis II. -/
theorem shift_zero : shift r a z 0 = 0 := by
  rw [shift_eq_of_le hr ha1 hz0 hza hmono le_rfl (by linarith)]; simp

end Shape

/-- **The shifted curve is continuous.** If `r` is continuous on `[0, 1]`, `a < 1` and
`0 ≤ z ≤ a`, then `shift r a z` is continuous on `[0, 1]`.

Algorithm 4 uses the buyer's monopoly quantile `a = qᵢ` and chooses `z = zᵢ`. Continuity here
holds for supplied `a, z` satisfying the displayed inequalities and does not require concavity.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, the
definition of `r̄ᵢ` (Figure 8). -/
theorem continuousOn_shift (hc : ContinuousOn r (Icc 0 1)) (ha1 : a < 1) (hz0 : 0 ≤ z)
    (hza : z ≤ a) : ContinuousOn (shift r a z) (Icc 0 1) := by
  refine continuousOn_tailor ?_ _
  have hm : ContinuousOn (fun q : ℝ => min (q + z) a) (Icc 0 1) :=
    (Continuous.min (continuous_id.add continuous_const) continuous_const).continuousOn
  refine (hc.comp hm (fun q hq => ?_)).sub continuousOn_const
  have hq0 : 0 ≤ q + z := by linarith [hq.1]
  exact ⟨le_min hq0 (hz0.trans hza), (min_le_right _ _).trans ha1.le⟩

/-- **At a zero cut the shift is the chop.** `shift r a 0 = chop r a`. -/
theorem shift_cut_zero : shift r a 0 = chop r a := by
  have : shiftFreeze r a 0 = fun q => flatAfter r a q - r 0 := by
    funext q; simp only [shiftFreeze, flatAfter, add_zero]
  rw [shift, chop, this, sub_zero]

/-! ## One step of the induction -/

/-- **A quantile cut does not decrease joint refusal.** Let `r` be continuous and concave
on `[0, 1]` with `r(0) ≥ 0`, nondecreasing on `[0, a]` for `0 < a < 1`, and
`r(q) = r(a)(1 - q)/(1 - a)` on `[a, 1]`. Let `0 ≤ z ≤ a`, `s ≥ 0`, `p > 0` with `p z ≤ r(z)` and
`r(a) - s - r(z) ≤ p (a - z)`. Then
`p/(p + s) (1 - sellQuantile r p) ≤ p/(p + (s + r(z))) (1 - sellQuantile (shift r a z) p)`.
For independent buyers each side is the probability that both values are strictly below `p`
before and after the shift, respectively. Each `sellQuantile` counts sales at equality.

In inequality (21), buyer `k` has curve `rₖ` and monopoly quantile `qₖ`. Algorithm 4 chooses
its cut `zₖ`; the price satisfies `1 < p ≤ θ`, and the special buyer's accumulated mass is
`sₖ₋₁ = r₀(0) + ∑_{i<k} rᵢ(zᵢ)`. Here `a, z, p, s` are supplied subject to the stated
hypotheses instead of being determined by the algorithm.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, inequality (21) in
Case II of Analysis III; there `p ∈ (1, θ]` and `z` is the cut of Algorithm 4. -/
theorem shift_feasible (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn r (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) (hz0 : 0 ≤ z) (hza : z ≤ a)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hpz : p * z ≤ r z)
    (hlinear : r a - s - r z ≤ p * (a - z)) :
    p / (p + s) * (1 - sellQuantile r p) ≤
      p / (p + (s + r z)) * (1 - sellQuantile (shift r a z) p) := by
  have h1a : 0 < 1 - a := by linarith
  have hr1 : r 1 = 0 := by rw [hlin 1 ⟨ha1.le, le_rfl⟩]; ring
  have hrz : 0 ≤ r z := by nlinarith
  have hRz : r z ≤ r a := hmono ⟨hz0, hza⟩ ⟨hz0.trans hza, le_rfl⟩ hza
  set c := r z
  set R := r a
  have hsc := concaveOn_shift hr ha1 hz0 hza hmono
  have hsct := continuousOn_shift hc ha1 hz0 hza
  have hs0 : 0 ≤ shift r a z 0 := by rw [shift_zero hr ha1 hz0 hza hmono]
  set y := sellQuantile (shift r a z) p with hy
  have hymem : y ∈ sellSet (shift r a z) p := sellQuantile_mem hsct hs0 p
  have hy0 : 0 ≤ y := hymem.1.1
  set σ := sellQuantile r p with hσ
  have hσmem : σ ∈ sellSet r p := sellQuantile_mem hc h0 p
  have hpos : 0 < p + s := by linarith
  have hpos' : 0 < p + (s + c) := by linarith
  rcases lt_or_ge y (a - z) with hya | hay
  · -- Case II.2: chord bound.
    have hy1 : y < 1 := by linarith
    have hpy : p * y = r (y + z) - c := by
      rw [mul_sellQuantile_eq hsct hs0 hy1]
      exact shift_eq_of_le hr ha1 hz0 hza hmono hy0 hya.le
    have hyz1 : y + z < 1 := by linarith
    have hryz : p * (y + z) ≤ r (y + z) := by linarith
    have hryz0 : 0 ≤ r (y + z) := by nlinarith
    have hden : 0 < p * (1 - (y + z)) + r (y + z) := by nlinarith
    set qs := r (y + z) / (p * (1 - (y + z)) + r (y + z)) with hqs
    have hqs_y : y + z ≤ qs := by rw [hqs, le_div_iff₀ hden]; nlinarith
    have hqs1 : qs ≤ 1 := by rw [hqs, div_le_one hden]; nlinarith
    have hmem : qs ∈ sellSet r p := by
      refine ⟨⟨(by linarith : (0 : ℝ) ≤ y + z).trans hqs_y, hqs1⟩, ?_⟩
      have hchord := chord_le hr (by rw [hr1]) (by linarith) hyz1 hqs_y hqs1
      unfold chord at hchord
      have hne1 : (1 - (y + z)) ≠ 0 := (by linarith : (0 : ℝ) < 1 - (y + z)).ne'
      have hne2 : p * (1 - (y + z)) + r (y + z) ≠ 0 := hden.ne'
      have : p * qs = r (y + z) * (1 - qs) / (1 - (y + z)) := by
        rw [hqs]; field_simp; ring
      linarith
    have hsq : qs ≤ σ := le_csSup (bddAbove_sellSet p) hmem
    have h1q : 1 - qs = p * (1 - (y + z)) / (p * (1 - z) + c) := by
      have e : p * (1 - (y + z)) + r (y + z) = p * (1 - z) + c := by linarith
      rw [hqs, e]
      have : 0 < p * (1 - z) + c := by rw [← e]; exact hden
      field_simp; linarith
    have hpc : 0 < p * (1 - z) + c := by nlinarith
    calc p / (p + s) * (1 - σ) ≤ p / (p + s) * (1 - qs) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = p / (p + s) * (p * (1 - (y + z)) / (p * (1 - z) + c)) := by rw [h1q]
      _ ≤ p / (p + (s + c)) * (1 - y) := by
          rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos']
          have hw : 0 ≤ 1 - (y + z) := by linarith
          have hw' : 1 - (y + z) ≤ 1 - z := by linarith
          nlinarith [mul_nonneg (mul_nonneg hw hs) hrz, mul_nonneg (mul_nonneg hpos.le hz0) hrz,
            mul_le_mul_of_nonneg_right hw' (mul_nonneg (mul_nonneg hpos.le hp.le) hz0),
            mul_nonneg hp.le hw]
  · -- Case II.1: both curves are on their linear parts.
    have hy1' : y < 1 := by
      rcases eq_or_lt_of_le hymem.1.2 with h | h
      · exfalso
        have := hymem.2
        rw [h, shift_eq_of_ge hr ha1 hz0 hza hmono (by linarith) le_rfl] at this
        simp at this; linarith
      · exact h
    have hpy : p * y = (R - c) * (1 - y) / (1 - (a - z)) := by
      rw [mul_sellQuantile_eq hsct hs0 hy1']
      exact shift_eq_of_ge hr ha1 hz0 hza hmono hay hymem.1.2
    have hpa : p * a ≤ R := by
      have hza' : z < a ∨ z = a := lt_or_eq_of_le hza
      rcases hza' with hlt | heq
      · have : p * (a - z) ≤ R - c := by
          have := hymem.2
          have hyle : a - z ≤ y := hay
          -- `y` sells at `p`, hence so does `a - z`
          have hmem' := mem_sellSet_of_le hsc hs0 hymem (by linarith) hyle
          have h2 := hmem'.2
          rw [shift_eq_of_le hr ha1 hz0 hza hmono (by linarith) le_rfl] at h2
          simpa [sub_add_cancel] using h2
        linarith
      · have h := hpz
        have hcR : c = R := by simp only [c, R, heq]
        rw [hcR, heq] at h; exact h
    have hσa : a ≤ σ := le_csSup (bddAbove_sellSet p) ⟨⟨ha0.le, ha1.le⟩, hpa⟩
    have hσ1 : σ < 1 := by
      rcases eq_or_lt_of_le hσmem.1.2 with h | h
      · exfalso; have := hσmem.2; rw [h, hr1] at this; linarith
      · exact h
    have hpσ : p * σ = R * (1 - σ) / (1 - a) := by
      rw [mul_sellQuantile_eq hc h0 hσ1]; exact hlin σ ⟨hσa, hσmem.1.2⟩
    have hB : 0 < 1 - (a - z) := by linarith
    have hy_eq : 1 - y = (1 - (a - z)) * p / ((1 - (a - z)) * p + (R - c)) := by
      have hd : 0 < (1 - (a - z)) * p + (R - c) := by nlinarith
      rw [eq_div_iff hd.ne']
      field_simp at hpy
      nlinarith
    have hs_eq : 1 - σ = (1 - a) * p / ((1 - a) * p + R) := by
      have hd : 0 < (1 - a) * p + R := by nlinarith
      rw [eq_div_iff hd.ne']
      field_simp at hpσ
      nlinarith
    rw [hy_eq, hs_eq]
    have hd1 : 0 < (1 - a) * p + R := by nlinarith
    have hd2 : 0 < (1 - (a - z)) * p + (R - c) := by nlinarith
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have key : 0 ≤ (p + s) * R * z + c * (1 - a) * (s + c - R + p * (a - z)) := by
      have h1 : 0 ≤ s + c - R + p * (a - z) := by linarith
      have hR0 : 0 ≤ R := by linarith
      exact add_nonneg (mul_nonneg (mul_nonneg hpos.le hR0) hz0)
        (mul_nonneg (mul_nonneg hrz h1a.le) h1)
    have hexp : p * ((1 - (a - z)) * p) * ((p + s) * ((1 - a) * p + R)) -
        p * ((1 - a) * p) * ((p + (s + c)) * ((1 - (a - z)) * p + (R - c))) =
        p * p * ((p + s) * R * z + c * (1 - a) * (s + c - R + p * (a - z))) := by ring
    have := mul_nonneg (mul_nonneg hp.le hp.le) key
    linarith

/-! ## Lemma 29 -/

/-- **Lemma 29 of Jin, Lu, Qi, Tang and Xiao.** Let `0 < a < 1`, `a < R`, `s ≥ 1/2` and
`v = R/a`. If `v (1 - v/(v + s) (1 - a)) ≤ 1`, then `R - s ≤ a`.

The source assumes the monopoly price `vₖ ≤ θ` and concludes `(rₖ(qₖ) - sₖ₋₁)/qₖ ≤ 1`.
It gets the displayed scalar feasibility premise at `v = R/a` using the two buyers' refusal
probabilities. Here `a`, `R` and `s` are real numbers; the scalar premise is assumed, not a
consequence of a distribution or threshold constructed by this theorem.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Lemma 29. -/
theorem lemma29 {R s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv : a < R) (hs : 1 / 2 ≤ s)
    (hfeas : R / a * (1 - R / a / (R / a + s) * (1 - a)) ≤ 1) : R - s ≤ a := by
  set v := R / a with hvdef
  have hv1 : 1 < v := by rw [hvdef, lt_div_iff₀ ha0]; linarith
  have hR : R = v * a := by rw [hvdef]; field_simp
  have hvs : 0 < v + s := by linarith
  have h2 : v * (v + s) - v ^ 2 * (1 - a) ≤ v + s := by
    have := hfeas
    rw [show v * (1 - v / (v + s) * (1 - a)) = (v * (v + s) - v ^ 2 * (1 - a)) / (v + s) by
      field_simp, div_le_one hvs] at this
    exact this
  -- `a (v - 1) ≤ s`
  have h3 : a * (v - 1) ≤ s := by
    have hq : a * v ^ 2 ≤ v + s - v * s := by nlinarith
    have hu : 0 < v - 1 := by linarith
    -- `(v + s - v s)(v - 1) ≤ s v²` for `s ≥ 1/2`, `v > 1`
    have hk : (v + s - v * s) * (v - 1) ≤ s * v ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by nlinarith : (0 : ℝ) ≤ 2 * v ^ 2 - 2 * v + 1)]
    have hv2 : 0 < v ^ 2 := by positivity
    have : a * v ^ 2 * (v - 1) ≤ s * v ^ 2 := le_trans (mul_le_mul_of_nonneg_right hq hu.le) hk
    nlinarith
  rw [hR]; nlinarith

/-! ## The objective side -/

/-- **Shifting does not raise the virtual quantile.** If `r` is concave on `[0, 1]` and
nondecreasing on `[0, a]`, `a < 1` and `0 ≤ z ≤ a`, then
`virtualQuantile (shift r a z) x ≤ virtualQuantile r x` for every `x > 0`. For the virtual law of
a concave curve this is the upper tail including equality, `Pr[∂₊r(U) ≥ x]`, for a uniform
quantile `U` (`virtualLaw_real_Ici`).

Analysis II(c) states `1 ≥ D̄ᵢ(x) ≥ Dᵢ(x)` for `x > 0` for buyers transformed using their
monopoly quantiles `qᵢ` and Algorithm 4's chosen `zᵢ`. Here `a` and `z` are supplied, and the
inequality compares inclusive upper tails. Their complements are the strict CDFs `Pr[Φ < x]`
(`virtualLaw_real_Iio`). If one uses the usual right-continuous CDF `G(x) = Pr[Φ ≤ x]`, the
inclusive upper tail is `1 - G(x⁻)`, not `1 - G(x)` at an atom.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, fact (c) of Analysis II. -/
theorem virtualQuantile_shift_le (hr : ConcaveOn ℝ (Icc 0 1) r) (ha1 : a < 1)
    (hz0 : 0 ≤ z) (hza : z ≤ a) (hmono : MonotoneOn r (Icc 0 a)) {x : ℝ} (hx : 0 < x) :
    virtualQuantile (shift r a z) x ≤ virtualQuantile r x := by
  have hsc := concaveOn_shift hr ha1 hz0 hza hmono
  have hg := concaveOn_shiftFreeze hr ha1 hz0 hza hmono
  have hg1 := shiftFreeze_one_nonneg ha1 hz0 hza hmono
  refine csSup_le_csSup (bddAbove_insert_virtualSet x) (insert_nonempty _ _) ?_
  rintro u (rfl | ⟨hu, hxu⟩)
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ ⟨hu, ?_⟩
    rcases lt_or_ge u (a - z) with hua | hau
    · -- `∂₊shift(u) = ∂₊r(u + z) ≤ ∂₊r(u)`
      have huz : u + z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
      have hd : HasDerivWithinAt (fun q => r (q + z) - r z) (rightSlope r (u + z)) (Ioi u) u := by
        have h1 := SingleItemPricing.hasDerivWithinAt_rightSlope
          (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) huz
        have h2 : HasDerivWithinAt (fun q : ℝ => q + z) 1 (Ioi u) u :=
          ((hasDerivAt_id u).add_const z).hasDerivWithinAt
        have h3 := HasDerivWithinAt.comp u h1 h2
          (fun q (hq : u < q) => show u + z < q + z by linarith)
        simpa using h3.sub_const (r z)
      have hshift : rightSlope (shift r a z) u = rightSlope r (u + z) := by
        unfold shift
        rw [rightSlope_tailor_of_lt hg hg1 (by linarith) hu.1 hua]
        have : rightSlope (shiftFreeze r a z) u = rightSlope (fun q => r (q + z) - r z) u := by
          refine Filter.EventuallyEq.derivWithin_eq ?_ (by simp [shiftFreeze, min_eq_left
            (by linarith : u + z ≤ a)])
          filter_upwards [Ioo_mem_nhdsGT hua] with q hq
          simp only [shiftFreeze, min_eq_left (by linarith [hq.2] : q + z ≤ a)]
        rw [this]
        exact hd.derivWithin (uniqueDiffWithinAt_Ioi u)
      have hanti := antitoneOn_rightSlope hr hu huz (by linarith : u ≤ u + z)
      rw [hshift] at hxu
      linarith
    · exfalso
      have hle : rightSlope (shift r a z) u ≤ 0 := by
        unfold shift
        rw [rightSlope_tailor_of_ge hg hg1 (by linarith) (by linarith) hau hu.2]
        have hga : 0 ≤ shiftFreeze r a z (a - z) := by
          simp only [shiftFreeze, sub_add_cancel, min_self]
          linarith [hmono ⟨hz0, hza⟩ ⟨hz0.trans hza, le_rfl⟩ hza]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
