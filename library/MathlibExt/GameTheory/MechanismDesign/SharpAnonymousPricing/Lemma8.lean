/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.APShape
public import MathlibExt.GameTheory.MechanismDesign.ShiftStep
public import MathlibExt.GameTheory.MechanismDesign.ShiftVirtualObjective
public import MathlibExt.GameTheory.MechanismDesign.ShiftAnonymousFeasibility

@[expose] public section

/-! # JQ Lemma 8 for given cut points (Appendix C.3, Analyses II and III)

Instance: the equal-revenue buyer with mass `r₀` and buyers `i : Fin n` whose curves `rᵢ` have
the Lemma 2 shape (monopoly quantile `aᵢ ∈ (0,1)`, monopoly price `vᵢ = rᵢ(aᵢ)/aᵢ > 1`). Given cut
points `zᵢ ∈ [0, aᵢ]` with `r₀ + Σᵢ rᵢ(zᵢ) = 1`, the shifted instance has the equal-revenue buyer
with mass `1` and curves `shift rᵢ aᵢ zᵢ`.

* `lemma8_objective` (Analysis II): the virtual objective
  `Ψ = r₀ + Σᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx` does not decrease.
* `lemma8_chain` (Analysis III, Case II, with Lemma 29): on any set `T ⊆ (1, ∞)` of prices at
  which every cut point still sells and which contains the monopoly price of every buyer cut
  strictly inside, if `r₀ ≥ 1/2` and the original instance earns at most `1` on `T`, the shifted
  instance earns no more than the original at every price in `T`.
* `lemma8_feasible_above` (Analysis III, Case I): for positive prices above the common slope
  bound of the shifted curves, `lemma8_feasible_above` bounds the shifted instance's
  anonymous-pricing revenue by one.

The choice of `θ` and of the cut points (Algorithm 4, lines 1–10) is not done here. -/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- `vTail r x` is `(virtualLaw r).real (Ici x)`, the virtual-value upper tail at `x`. -/
noncomputable def vTail (r : ℝ → ℝ) (x : ℝ) : ℝ := (virtualLaw r).real (Ici x)

/-- `virtualObjective r₀ r` is `r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - vTail (r i) x))`. -/
noncomputable def virtualObjective {n : ℕ} (r₀ : ℝ) (r : Fin n → ℝ → ℝ) : ℝ :=
  r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - vTail (r i) x))

/-- Regular revenue-curve shape for a buyer curve `r` with monopoly quantile `a`: `r` is concave
and continuous on `[0, 1]`, `r 0 ≥ 0`, `a ∈ (0, 1)`, `r` is nondecreasing on `[0, a]`, and `r q
= r a * (1 - q) / (1 - a)` for every `q ∈ [a, 1]`. -/
structure Lemma2Shape (r : ℝ → ℝ) (a : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) r
  cont : ContinuousOn r (Icc 0 1)
  zero_nonneg : 0 ≤ r 0
  pos : 0 < a
  lt_one : a < 1
  mono : MonotoneOn r (Icc 0 a)
  lin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)

/-- For any curve `r` and real `x`, `vTail r x ∈ [0, 1]`. -/
lemma vTail_mem (r : ℝ → ℝ) (x : ℝ) : vTail r x ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For any curve `r`, `vTail r` is measurable. -/
lemma measurable_vTail (r : ℝ → ℝ) : Measurable (vTail r) := by
  have h : Antitone (vTail r) := fun x y hxy => measureReal_mono (Ici_subset_Ici.mpr hxy)
  exact h.measurable

namespace Lemma2Shape

variable {r : ℝ → ℝ} {a z : ℝ} (h : Lemma2Shape r a)
include h

/-- Given `Lemma2Shape r a`, `0 ≤ r a`. -/
lemma peak_nonneg : 0 ≤ r a :=
  le_trans h.zero_nonneg (h.mono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos.le)

/-- Given `Lemma2Shape r a` and `q ∈ [0, 1]`, `r q ≤ r a`. -/
lemma le_peak {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : r q ≤ r a := by
  rcases le_total q a with hqa | haq
  · exact h.mono ⟨hq.1, hqa⟩ ⟨h.pos.le, le_rfl⟩ hqa
  · rw [h.lin q ⟨haq, hq.2⟩]
    have h1a : 0 < 1 - a := by linarith [h.lt_one]
    rw [div_le_iff₀ h1a]; nlinarith [hq.2, h.peak_nonneg]

/-- Given `Lemma2Shape r a`, `vTail r` is integrable on `(0, ∞)`. -/
lemma integrableOn_vTail : IntegrableOn (vTail r) (Ioi 0) :=
  integrableOn_virtualLaw_real_Ici h.concave h.cont

/-- Given `Lemma2Shape r a`, `∫ x in Ioi 0, vTail r x = r a - r 0`. -/
lemma integral_vTail : ∫ x in Ioi 0, vTail r x = r a - r 0 := by
  have := add_integral_virtualLaw_real_Ici_eq h.concave h.cont ⟨h.pos.le, h.lt_one.le⟩
    (fun q hq => h.le_peak hq)
  unfold vTail; linarith

/-- Given `Lemma2Shape r a`, `0 ≤ z ≤ a`, and `q ∈ [0, 1]`, `shift r a z q ≤ shift r a z (a -
z)`. -/
lemma shift_le_peak (hz0 : 0 ≤ z) (hza : z ≤ a) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    shift r a z q ≤ shift r a z (a - z) := by
  have hR : r z ≤ r a := h.mono ⟨hz0, hza⟩ ⟨h.pos.le, le_rfl⟩ hza
  rw [shift_eq_of_le h.concave h.lt_one hz0 hza h.mono (by linarith) le_rfl, sub_add_cancel]
  rcases le_total q (a - z) with hqa | haq
  · rw [shift_eq_of_le h.concave h.lt_one hz0 hza h.mono hq.1 hqa]
    linarith [h.mono ⟨by linarith [hq.1], by linarith⟩ ⟨h.pos.le, le_rfl⟩ (by linarith :
      q + z ≤ a)]
  · rw [shift_eq_of_ge h.concave h.lt_one hz0 hza h.mono haq hq.2]
    have hB : 0 < 1 - (a - z) := by linarith [h.lt_one]
    rw [div_le_iff₀ hB]; nlinarith

/-- Given `Lemma2Shape r a` and `0 ≤ z ≤ a`, `vTail (shift r a z)` is integrable on `(0, ∞)`. -/
lemma integrableOn_vTail_shift (hz0 : 0 ≤ z) (hza : z ≤ a) :
    IntegrableOn (vTail (shift r a z)) (Ioi 0) :=
  integrableOn_virtualLaw_real_Ici (concaveOn_shift h.concave h.lt_one hz0 hza h.mono)
    (continuousOn_shift h.cont h.lt_one hz0 hza)

/-- Given `Lemma2Shape r a` and `0 ≤ z ≤ a`, `∫ x in Ioi 0, vTail (shift r a z) x = r a - r z`. -/
lemma integral_vTail_shift (hz0 : 0 ≤ z) (hza : z ≤ a) :
    ∫ x in Ioi 0, vTail (shift r a z) x = r a - r z := by
  have := add_integral_virtualLaw_real_Ici_eq (concaveOn_shift h.concave h.lt_one hz0 hza h.mono)
    (continuousOn_shift h.cont h.lt_one hz0 hza) ⟨by linarith, by linarith [h.lt_one]⟩
    (fun q hq => h.shift_le_peak hz0 hza hq)
  rw [shift_zero h.concave h.lt_one hz0 hza h.mono,
    shift_eq_of_le h.concave h.lt_one hz0 hza h.mono (by linarith) le_rfl, sub_add_cancel] at this
  unfold vTail; linarith

/-- Given `Lemma2Shape r a`, `0 ≤ z ≤ a`, and `0 < x`, `vTail (shift r a z) x ≤ vTail r x`. -/
lemma vTail_shift_le (hz0 : 0 ≤ z) (hza : z ≤ a) {x : ℝ} (hx : 0 < x) :
    vTail (shift r a z) x ≤ vTail r x := by
  unfold vTail
  rw [virtualLaw_real_Ici (concaveOn_shift h.concave h.lt_one hz0 hza h.mono),
    virtualLaw_real_Ici h.concave]
  exact virtualQuantile_shift_le h.concave h.lt_one hz0 hza h.mono hx

/-- Given `Lemma2Shape r a` and `a < r a`, `sellQuantile r (r a / a) = a`. -/
lemma sellQuantile_peak (hv : a < r a) : sellQuantile r (r a / a) = a := by
  have hR : 0 < r a := by linarith [h.pos]
  have ha : 0 < a := h.pos
  rw [SingleItemPricing.sellQuantile_of_linearTail h.cont h.zero_nonneg h.pos h.lt_one h.lin hR
    (div_pos hR ha) le_rfl]
  have e : (1 - a) * (r a / a) + r a = r a / a := by field_simp; ring
  rw [e, div_div_eq_mul_div]
  field_simp

end Lemma2Shape

/-! ## Products of numbers in `[0, 1]` -/

/-- For `x, y : Fin n → ℝ` with `0 ≤ y i ≤ x i ≤ 1` for all `i`, `∏ i, x i - ∏ i, y i ≤ ∑ i, (x
i - y i)`. -/
theorem prod_sub_prod_le_sum : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ x i) → (∀ i, x i ≤ 1) → ∏ i, x i - ∏ i, y i ≤ ∑ i, (x i - y i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, x, y, hy, hyx, hx1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_sub_prod_le_sum (fun i => x i.succ) (fun i => y i.succ) (fun i => hy _)
      (fun i => hyx _) (fun i => hx1 _)
    have hX : ∏ i : Fin n, x i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hy _).trans (hyx _)) (fun i _ => hx1 _)
    have hY : 0 ≤ ∏ i : Fin n, y i.succ := Finset.prod_nonneg fun i _ => hy _
    have h0 := hy 0
    have h01 := hyx 0
    have hx0 := hx1 0
    have hS : 0 ≤ ∑ i : Fin n, (x i.succ - y i.succ) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hyx _)
    have e : x 0 * ∏ i : Fin n, x i.succ - y 0 * ∏ i : Fin n, y i.succ =
        (x 0 - y 0) * ∏ i : Fin n, x i.succ +
          y 0 * (∏ i : Fin n, x i.succ - ∏ i : Fin n, y i.succ) := by
      ring
    have h1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h01)
    have h2 := mul_le_mul_of_nonneg_left ih h0
    have h3 : y 0 * ∑ i : Fin n, (x i.succ - y i.succ) ≤ ∑ i : Fin n, (x i.succ - y i.succ) := by
      nlinarith
    linarith

/-- For measurable `[0, 1]`-valued functions `G i : ℝ → ℝ` integrable on `(0, ∞)`, `x ↦ 1 - ∏ i,
(1 - G i x)` is integrable on `(0, ∞)`. -/
lemma integrableOn_one_sub_prod {n : ℕ} {G : Fin n → ℝ → ℝ} (hm : ∀ i, Measurable (G i))
    (hG : ∀ i x, G i x ∈ Icc (0 : ℝ) 1) (hi : ∀ i, IntegrableOn (G i) (Ioi 0)) :
    IntegrableOn (fun x => 1 - ∏ i, (1 - G i x)) (Ioi 0) := by
  refine (integrable_finsetSum Finset.univ fun i _ => hi i).mono' ?_ ?_
  · exact (measurable_const.sub (Finset.measurable_prod _ fun i _ =>
      measurable_const.sub (hm i))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have hle := prod_sub_prod_le_sum (fun _ => (1 : ℝ)) (fun i => 1 - G i x)
      (fun i => by linarith [(hG i x).2]) (fun i => by linarith [(hG i x).1]) (fun _ => le_rfl)
    have hnn : 0 ≤ 1 - ∏ i, (1 - G i x) := by
      have : ∏ i, (1 - G i x) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hG i x).2])
        (fun i _ => by linarith [(hG i x).1])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [Finset.prod_const_one, sub_sub_cancel] at hle
    simpa only [Finset.sum_apply] using hle

/-! ## Analysis II: the objective -/

/-- **Virtual objective monotonicity under quantile-cut shifts.** For `n` curves with
`Lemma2Shape (r i) (a i)`, cut points `0 ≤ z i ≤ a i`, and `r₀ + ∑ i, r i (z i) = 1`, we have
`virtualObjective r₀ r ≤ virtualObjective 1 (fun i => shift (r i) (a i) (z i))`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Lemma 8, Analysis II). -/
theorem lemma8_objective {n : ℕ} {r : Fin n → ℝ → ℝ} {a z : Fin n → ℝ} {r₀ : ℝ}
    (hshape : ∀ i, Lemma2Shape (r i) (a i)) (hz0 : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a i)
    (hsum : r₀ + ∑ i, r i (z i) = 1) :
    virtualObjective r₀ r ≤ virtualObjective 1 fun i => shift (r i) (a i) (z i) := by
  have h := sum_add_integral_virtualLaw_le_shift (fun i => (hshape i).concave)
    (fun i => (hshape i).cont) (fun i => (hshape i).zero_nonneg) (fun i => (hshape i).pos)
    (fun i => (hshape i).lt_one) (fun i => (hshape i).mono) (fun i => (hshape i).lin) hz0 hza
  have h0 : ∀ i, shift (r i) (a i) (z i) 0 = 0 := fun i =>
    shift_zero (hshape i).concave (hshape i).lt_one (hz0 i) (hza i) (hshape i).mono
  unfold virtualObjective vTail
  simp only [h0, Finset.sum_const_zero, add_zero]
  linarith

/-! ## Analysis III: feasibility -/

section Chain

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a z : Fin n → ℝ} {r₀ : ℝ}

private lemma apRevenueAt_eq_integral (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ℝ) : apRevenueAt μ p = ∫ v, SingleItemPricing.anonymousReceipt p v ∂Measure.pi μ := by
  rw [SingleItemPricing.expectedAnonymousRevenue_eq]
  rfl

private lemma isProbabilityMeasure_cons {b : ℝ} (s : Fin n → ℝ → ℝ) (i : Fin (n + 1)) :
    IsProbabilityMeasure
      ((Fin.cons (equalRevenueLaw b) fun i => valueLaw (s i) : Fin (n + 1) → Measure ℝ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change IsProbabilityMeasure (valueLaw _); infer_instance
  · change IsProbabilityMeasure (valueLaw _); infer_instance

/-- **Anonymous-pricing revenue comparison on a cut-selling price set after shifting.** For `n`
curves with `Lemma2Shape (r i) (a i)` and `a i < r i (a i)`, cuts `0 ≤ z i ≤ a i`, `1 / 2 ≤ r₀`,
`r₀ + ∑ i, r i (z i) = 1`, and a price set `T ⊆ (1, ∞)` where every `p ∈ T` satisfies `p * z i ≤
r i (z i)`, every `i` with `z i < a i` has `r i (a i) / a i ∈ T`, and the original instance
`(equalRevenueLaw r₀, valueLaw (r i))` has `apRevenueAt ... p ≤ 1` for all `p ∈ T`: at every `p
∈ T`, the shifted instance `(equalRevenueLaw 1, valueLaw (shift (r i) (a i) (z i)))` earns at
most the original instance's `apRevenueAt` at `p`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Appendix C.3 (Lemma 8,
Analysis III, Case II, and Lemma 29); generalized here from `T = (1, θ]` to any price set `T ⊆
(1, ∞)` satisfying the cut and peak hypotheses. -/
theorem lemma8_chain (hshape : ∀ i, Lemma2Shape (r i) (a i)) (hv : ∀ i, a i < r i (a i))
    (hz0 : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a i) (hr₀ : 1 / 2 ≤ r₀)
    (hsum : r₀ + ∑ i, r i (z i) = 1) {T : Set ℝ} (hT : T ⊆ Ioi 1)
    (hsell : ∀ p ∈ T, ∀ i, p * z i ≤ r i (z i))
    (hpeak : ∀ i, z i < a i → r i (a i) / a i ∈ T)
    (hfeas : ∀ p ∈ T,
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ) p ≤ 1)
    {p : ℝ} (hp : p ∈ T) :
    apRevenueAt (Fin.cons (equalRevenueLaw 1) fun i => valueLaw (shift (r i) (a i) (z i)) :
        Fin (n + 1) → Measure ℝ) p ≤
      apRevenueAt (Fin.cons (equalRevenueLaw r₀) fun i => valueLaw (r i) :
        Fin (n + 1) → Measure ℝ) p := by
  have : IsProbabilityMeasure (equalRevenueLaw r₀) := isProbabilityMeasure_cons (b := r₀) r 0
  have : IsProbabilityMeasure (equalRevenueLaw 1) := isProbabilityMeasure_cons (b := 1) r 0
  have := isProbabilityMeasure_cons (b := r₀) r
  have := isProbabilityMeasure_cons (b := 1) fun i => shift (r i) (a i) (z i)
  rw [apRevenueAt_eq_integral, apRevenueAt_eq_integral]
  exact SingleItemPricing.integral_anonymousReceipt_shift_le (equalRevenueLaw r₀)
    (equalRevenueLaw 1) (fun i => (hshape i).concave) (fun i => (hshape i).cont)
    (fun i => (hshape i).zero_nonneg) (fun i => (hshape i).pos) (fun i => (hshape i).lt_one)
    (fun i => (hshape i).mono) (fun i => (hshape i).lin) hv hz0 hza hr₀ hsum hT
    (fun q hq => leftCDF_equalRevenueLaw (by linarith) (lt_trans one_pos (hT hq)))
    (fun q hq => leftCDF_equalRevenueLaw zero_le_one (lt_trans one_pos (hT hq))) hsell hpeak
    (fun q hq => (apRevenueAt_eq_integral _ q).symm.trans_le (hfeas q hq)) hp

/-- **Anonymous-pricing feasibility above the shifted slope bound.** For `n` curves with
`Lemma2Shape (r i) (a i)`, cuts `0 ≤ z i ≤ a i`, and `θ` such that `shift (r i) (a i) (z i) q ≤
θ * q` for every `i` and `q ∈ [0, 1]`, at every price `p > θ` with `p > 0` we have `apRevenueAt
(Fin.cons (equalRevenueLaw 1) (fun i => valueLaw (shift (r i) (a i) (z i)))) p ≤ 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Appendix C.3 (Lemma 8,
Analysis III, Case I). -/
theorem lemma8_feasible_above (hshape : ∀ i, Lemma2Shape (r i) (a i)) (hz0 : ∀ i, 0 ≤ z i)
    (hza : ∀ i, z i ≤ a i) {θ : ℝ}
    (hbelow : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, shift (r i) (a i) (z i) q ≤ θ * q)
    {p : ℝ} (hp : θ < p) (hp0 : 0 < p) :
    apRevenueAt (Fin.cons (equalRevenueLaw 1) fun i => valueLaw (shift (r i) (a i) (z i)) :
        Fin (n + 1) → Measure ℝ) p ≤ 1 := by
  have : IsProbabilityMeasure (equalRevenueLaw 1) := isProbabilityMeasure_cons (b := 1) r 0
  have := isProbabilityMeasure_cons (b := 1) fun i => shift (r i) (a i) (z i)
  have h := SingleItemPricing.integral_anonymousReceipt_cons_eq_of_le_mul (equalRevenueLaw 1)
    (s := fun i => shift (r i) (a i) (z i))
    (fun i => concaveOn_shift (hshape i).concave (hshape i).lt_one (hz0 i) (hza i)
      (hshape i).mono)
    (fun i => continuousOn_shift (hshape i).cont (hshape i).lt_one (hz0 i) (hza i))
    (fun i => (shift_zero (hshape i).concave (hshape i).lt_one (hz0 i) (hza i)
      (hshape i).mono).ge) one_pos hbelow hp hp0 (leftCDF_equalRevenueLaw zero_le_one hp0)
  rw [apRevenueAt_eq_integral, h.1]
  exact h.2.le

end Chain

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
