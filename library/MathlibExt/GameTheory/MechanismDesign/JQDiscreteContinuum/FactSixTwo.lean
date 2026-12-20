/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Dilation

/-! # Fact 6.2: the dilated instance of Algorithm 1 as actual laws

Algorithm 1 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) replaces each buyer's virtual value
CDF `D` by `D*(p) = D((1 + ε) p)` on `(1, u*]`, by `D(1 + ε)` on `(0, 1]` and by `1` above `u*`,
and the proof of Lemma 13 uses Fact 6.2 for the value CDFs: `F((1 + ε) p) ≤ F*(p)`.

Here buyers are revenue curves `r` on `[0, 1]` with their actual value laws
`valueLaw r` (the price `r(U)/U` at a uniform quantile `U`; `RevenueCurveLaw`). Write `c = 1 + ε`.

* `valueLaw_real_Iio_le_of_mul_le`: if `c r* ≤ r` on `[0, 1]`, then `F(c p) ≤ F*(p)` for every
  price `p` (`F`, `F*` the left CDFs of `valueLaw r`, `valueLaw r*`).
  This is the comparison of Fact 6.2 used in Lemma 13, proved directly from the selling quantiles.
* `virtualLaw_div_real_Iio`: the curve `r / c` has virtual value CDF exactly `x ↦ D(c x)`, the
  dilation of Algorithm 1, line 2.
* `dilateCurve r c u a = tailor (q ↦ min (r q / c) (u q)) a`: the curve `r / c` with prices
  capped at `u` (so `F* = 1` above `u`, `valueLaw_real_Iio_eq_one_of_le`) and tailored to the
  chord at quantile `a` (a tailoring used here for the value-law comparison; that it yields
  constraint (C1) for the dilated buyer is not proved here). It is concave,
  continuous, `0` at `0`, and below `r / c`, so the comparison applies.
* `rightSlope_le_of_cap`: virtual values are at most a price cap (premise `htop` of Lemma 20).
* `lemma13_of_curves`: Lemma 13 and hybrid feasibility for the dilated instance of an actual
  instance of revenue curves, from constraint (C2) of the input.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant

variable {r s : ℝ → ℝ} {c : ℝ}

/-- For `c > 0`, `s(0) ≥ 0`, and `c * s q ≤ r q` on `[0, 1]`, the selling quantiles are ordered:
`sellQuantile s p ≤ sellQuantile r (c * p)` for every price `p`. -/
theorem sellQuantile_le_of_mul_le (hc : 0 < c) (hs0 : 0 ≤ s 0)
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, c * s q ≤ r q) (p : ℝ) :
    sellQuantile s p ≤ sellQuantile r (c * p) :=
  csSup_le_csSup (bddAbove_sellSet _) ⟨0, zero_mem_sellSet hs0 p⟩ fun q hq =>
    ⟨hq.1, by nlinarith [hq.2, hle q hq.1, mul_le_mul_of_nonneg_left hq.2 hc.le]⟩

/-- **Fact 6.2, the comparison used in Lemma 13.** For `c > 0`, curves `r` and `s` concave and
continuous on `[0, 1]` with `r(0) ≥ 0`, `s(0) ≥ 0`, and `c * s q ≤ r q` on `[0, 1]`, `(valueLaw
r).real (Iio (c * p)) ≤ (valueLaw s).real (Iio p)` for every `p`. -/
theorem valueLaw_real_Iio_le_of_mul_le (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hcr : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (hs : ConcaveOn ℝ (Icc 0 1) s)
    (hcs : ContinuousOn s (Icc 0 1)) (hs0 : 0 ≤ s 0)
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, c * s q ≤ r q) (p : ℝ) :
    (valueLaw r).real (Iio (c * p)) ≤ (valueLaw s).real (Iio p) := by
  rw [valueLaw_real_Iio hr hcr hr0, valueLaw_real_Iio hs hcs hs0]
  linarith [sellQuantile_le_of_mul_le hc hs0 hle p]

/-- The value CDF is positive above the lowest value `r(1)`. -/
theorem valueLaw_real_Iio_pos (hr : ConcaveOn ℝ (Icc 0 1) r) (hcr : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {x : ℝ} (hx : r 1 < x) : 0 < (valueLaw r).real (Iio x) := by
  rw [valueLaw_real_Iio hr hcr hr0]
  have hmem := sellQuantile_mem hcr hr0 x
  rcases eq_or_lt_of_le hmem.1.2 with h | h
  · have := hmem.2
    rw [h, mul_one] at this
    linarith
  · linarith

/-- Prices capped at `u`: if `s q ≤ u q` on `[0, 1]` and `u < p`, nothing sells at `p`. -/
theorem valueLaw_real_Iio_eq_one_of_le (hs : ConcaveOn ℝ (Icc 0 1) s)
    (hcs : ContinuousOn s (Icc 0 1)) (hs0 : 0 ≤ s 0) {u : ℝ}
    (hcap : ∀ q ∈ Icc (0 : ℝ) 1, s q ≤ u * q) {p : ℝ} (hp : u < p) :
    (valueLaw s).real (Iio p) = 1 := by
  rw [valueLaw_real_Iio hs hcs hs0]
  have : sellQuantile s p = 0 := by
    apply le_antisymm _ (sellQuantile_mem hcs hs0 p).1.1
    refine csSup_le ⟨0, zero_mem_sellSet hs0 p⟩ fun q hq => ?_
    by_contra h
    push Not at h
    have := hq.2.trans (hcap q hq.1)
    nlinarith
  rw [this, sub_zero]

/-! ### The dilated virtual law -/

/-- Scaling the curve by `1/c` scales every virtual value by `1/c`. -/
theorem rightSlope_div (r : ℝ → ℝ) (c u : ℝ) :
    rightSlope (fun q => r q / c) u = rightSlope r u / c :=
  derivWithin_div_const r c

/-- **Algorithm 1, line 2 (globally divided curve).** For `c > 0`, `r` concave on `[0, 1]`, and
any `x`, the virtual-value CDF of the globally divided curve `q ↦ r q / c` equals `D(c * x)`. -/
theorem virtualLaw_div_real_Iio (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    (virtualLaw (fun q => r q / c)).real (Iio x) = (virtualLaw r).real (Iio (c * x)) := by
  have hrc : ConcaveOn ℝ (Icc 0 1) (fun q => r q / c) := by
    have := hr.smul (inv_nonneg.2 hc.le)
    refine this.congr fun q _ => ?_
    simp [div_eq_inv_mul]
  rw [virtualLaw_real_Iio hrc, virtualLaw_real_Iio hr]
  have hset : virtualSet (fun q => r q / c) x = virtualSet r (c * x) := by
    unfold virtualSet
    ext u
    simp only [mem_ofPred_eq, rightSlope_div]
    constructor
    · rintro ⟨hu, h⟩; exact ⟨hu, by rwa [le_div_iff₀ hc, mul_comm] at h⟩
    · rintro ⟨hu, h⟩; exact ⟨hu, by rwa [le_div_iff₀ hc, mul_comm]⟩
  rw [virtualQuantile, virtualQuantile, hset]

/-! ### The dilated, capped and tailored curve -/

/-- The curve of a buyer in the dilated instance: `r / c`, prices capped at `u`, tailored at `a`. -/
noncomputable def dilateCurve (r : ℝ → ℝ) (c u a : ℝ) : ℝ → ℝ :=
  tailor (fun q => min (r q / c) (u * q)) a

variable {u a : ℝ}

private theorem concaveOn_capped (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) :
    ConcaveOn ℝ (Icc 0 1) (fun q => min (r q / c) (u * q)) := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun q => r q / c) :=
    (hr.smul (inv_nonneg.2 hc.le)).congr fun q _ => by simp [div_eq_inv_mul]
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => u * q) :=
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; apply le_of_eq; ring⟩
  exact h1.inf h2

/-- For `c > 0` and a curve `r` concave on `[0, 1]`, the dilated and tailored curve `dilateCurve
r c u a` is concave on `[0, 1]`. -/
theorem concaveOn_dilateCurve (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) :
    ConcaveOn ℝ (Icc 0 1) (dilateCurve r c u a) :=
  concaveOn_tailor (concaveOn_capped hc hr) a

/-- For a curve `r` continuous on `[0, 1]`, the dilated curve `dilateCurve r c u a` is
continuous on `[0, 1]`. -/
theorem continuousOn_dilateCurve (hcr : ContinuousOn r (Icc 0 1)) :
    ContinuousOn (dilateCurve r c u a) (Icc 0 1) :=
  continuousOn_tailor ((hcr.div_const c).inf (continuousOn_const.mul continuousOn_id)) a

/-- For `c > 0`, `r` concave on `[0, 1]` with `r(0), r(1) ≥ 0`, `u ≥ 0` and `0 ≤ a < 1`, the
dilated curve vanishes at `0`: `dilateCurve r c u a 0 = 0`. -/
theorem dilateCurve_zero (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0)
    (hr1 : 0 ≤ r 1) (hu : 0 ≤ u) (ha0 : 0 ≤ a) (ha1 : a < 1) : dilateCurve r c u a 0 = 0 := by
  unfold dilateCurve
  rw [tailor_zero (concaveOn_capped hc hr) (le_min (div_nonneg hr1 hc.le) (by simpa using hu))
    ha0 ha1]
  simp only [mul_zero]
  exact min_eq_right (div_nonneg hr0 hc.le)

/-- For `c > 0` and any quantile `q`, `c * dilateCurve r c u a q ≤ r q`. -/
theorem mul_dilateCurve_le (hc : 0 < c) {q : ℝ} : c * dilateCurve r c u a q ≤ r q := by
  have h : dilateCurve r c u a q ≤ r q / c := (tailor_le q).trans (min_le_left _ _)
  rw [le_div_iff₀ hc] at h
  linarith

/-- For any quantile `q`, the dilated curve obeys the linear cap `dilateCurve r c u a q ≤ u *
q`. -/
theorem dilateCurve_le_cap {q : ℝ} : dilateCurve r c u a q ≤ u * q :=
  (tailor_le q).trans (min_le_right _ _)

/-! ### Lemma 13 for an instance of revenue curves -/

/-- **Dilation cutoff bounds and hybrid feasibility from an actual instance.** Let buyer `i ∈ s`
have a concave continuous revenue curve `r i` on `[0, 1]` with `r i 0 ≥ 0` and `0 ≤ r i 1 ≤ 1`,
and let the input satisfy constraint (C2) in potential form for its value laws. For `ε ∈ (0,
1)`, `u* = R⁻¹(ε)`, and any tailoring quantiles `aa i ∈ [0, 1)`, the dilated instance
`dilateCurve (r i) (1 + ε) u* (aa i)` satisfies `ε²/16 ≤ δ* ≤ ε/2`, `u* < γ* ≤ 33/ε²`, and
`Cont(γ*) ∪ {F*}` satisfies (C2) at every price `p > 1`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§5.1, Lemma 13 (Appendix E.1) states `ε²/32 ≤ δ* ≤ ε/2` and `u* ≤ γ* ≤ 33/ε²`; the stronger
bounds `ε²/16 ≤ δ*` and `u* < γ*` proved here come from `slackParam_ge` and `uStar_lt_gammaStar`
in `Preprocessing.lean`. -/
theorem lemma13_of_curves {ι : Type*} {s : Finset ι} {rr : ι → ℝ → ℝ} {aa : ι → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hcr : ∀ i ∈ s, ContinuousOn (rr i) (Icc 0 1)) (hr0 : ∀ i ∈ s, 0 ≤ rr i 0)
    (hr1 : ∀ i ∈ s, 0 ≤ rr i 1) (hr1' : ∀ i ∈ s, rr i 1 ≤ 1)
    (ha0 : ∀ i ∈ s, 0 ≤ aa i) (ha1 : ∀ i ∈ s, aa i < 1)
    (hC2 : ∀ x, 1 < x → totalPotential s (fun i p => (valueLaw (rr i)).real (Iio p)) x ≤ R x) :
    let Fs := fun i p => (valueLaw (dilateCurve (rr i) (1 + ε) (Rinv ε) (aa i))).real (Iio p)
    ε ^ 2 / 16 ≤ slackParam ε (totalPotential s Fs) ∧
      slackParam ε (totalPotential s Fs) ≤ ε / 2 ∧
      Rinv ε < Rinv (slackParam ε (totalPotential s Fs)) ∧
      Rinv (slackParam ε (totalPotential s Fs)) ≤ 33 / ε ^ 2 ∧
      ∀ p, 1 < p → R (max p (Rinv (slackParam ε (totalPotential s Fs)))) +
        totalPotential s Fs p ≤ R p := by
  intro Fs
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hu := one_lt_Rinv hε0
  have hd : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (dilateCurve (rr i) (1 + ε) (Rinv ε) (aa i)) :=
    fun i hi => concaveOn_dilateCurve hc (hr i hi)
  have hdc : ∀ i ∈ s, ContinuousOn (dilateCurve (rr i) (1 + ε) (Rinv ε) (aa i)) (Icc 0 1) :=
    fun i hi => continuousOn_dilateCurve (hcr i hi)
  have hd0 : ∀ i ∈ s, 0 ≤ dilateCurve (rr i) (1 + ε) (Rinv ε) (aa i) 0 := fun i hi => by
    rw [dilateCurve_zero hc (hr i hi) (hr0 i hi) (hr1 i hi) (by linarith) (ha0 i hi) (ha1 i hi)]
  refine lemma13_of_dilation hε0 hε1 hC2 (fun i hi x hx => ?_) (fun i hi p _ => ⟨?_, ?_⟩)
    (fun i hi p hp => ?_)
  · exact valueLaw_real_Iio_pos (hr i hi) (hcr i hi) (hr0 i hi) (by linarith [hr1' i hi])
  · exact valueLaw_real_Iio_le_of_mul_le hc (hr i hi) (hcr i hi) (hr0 i hi) (hd i hi) (hdc i hi)
      (hd0 i hi) (fun q _ => mul_dilateCurve_le hc) p
  · exact measureReal_le_one
  · exact valueLaw_real_Iio_eq_one_of_le (hd i hi) (hdc i hi) (hd0 i hi)
      (fun q _ => dilateCurve_le_cap) hp

/-! ### Virtual values below a price cap -/

/-- **Virtual values are at most the price cap.** For a concave curve with `r 0 ≥ 0` and prices
at most `U` (`r q ≤ U q`), every right derivative on `(0, 1)` is at most `U`. In Lemma 20 this is
the premise `htop` with `U = γ`. -/
theorem rightSlope_le_of_cap (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0) {U : ℝ}
    (hcap : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ U * q) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    rightSlope r x ≤ U := by
  have hi : x ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hx
  have hl := hr.neg.differentiableWithinAt_Iio_of_mem_interior hi
  have hl' : DifferentiableWithinAt ℝ r (Iio x) x := by simpa using hl.neg
  have h1 := (show rightSlope r x ≤ derivWithin r (Iio x) x from by
      simpa only [rightSlope, derivWithin.neg, neg_le_neg_iff] using
        hr.neg.leftDeriv_le_rightDeriv_of_mem_interior hi)
  have h2 := hr.leftDeriv_le_slope (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    ⟨hx.1.le, hx.2.le⟩ hx.1 hl'
  have h3 : slope r 0 x ≤ U := by
    rw [slope_def_field, sub_zero, div_le_iff₀ hx.1]
    linarith [hcap x ⟨hx.1.le, hx.2.le⟩]
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
