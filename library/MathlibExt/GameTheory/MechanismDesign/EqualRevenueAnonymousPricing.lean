/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

@[expose] public section

/-! # Anonymous pricing below the smallest cutoff price (Lemma 9 of Jin, Lu, Qi, Tang and Xiao)

* `strictMonoOn_mul_one_sub_prod_div`: for scales `cᵢ ≥ 0`, some `cᵢ > 0`, the function
  `p ↦ p (1 - ∏ᵢ p/(p + cᵢ))` is strictly increasing on `(0, ∞)`;
* `strictMonoOn_integral_anonymousReceipt_of_real_Iio`: if the buyers are independent and each
left CDF equals
  `p / (p + cᵢ)` at the prices `p ∈ (0, V]`, with some `cᵢ > 0`, the expected receipt of the
  common posted price is strictly increasing on `(0, V]`;
* `sellQuantile_of_linearTail`, `real_Iio_valueLaw_of_linearTail`: a revenue curve continuous and
  concave on `[0, 1]` with a positive knot `R = r(a)` and linear from `(a, R)` to `(1, 0)`,
  `0 < a < 1`, sells a price `p ∈ (0, R/a]` with probability `R / ((1 - a) p + R)`; so its law has
  left CDF `p / (p + R/(1 - a))` there. `R/a` is a cutoff price: nothing here assumes that `a`
  maximizes `r`. For `r(q) = 1 - q` and `a = 1/2` the hypotheses hold, but the curve is largest
  at `q = 0`, not at `a`;
* `strictMonoOn_integral_anonymousReceipt_of_linearTail`: for independent buyers with such curves,
  at least one buyer, the expected receipt of the common posted price is strictly increasing on
  `(0, V]` for every `V` at most every cutoff price `Rᵢ/aᵢ`;
* `strictMonoOn_integral_anonymousReceipt_cons_of_linearTail` (Lemma 9): the same with an extra
  special buyer whose left CDF is `p / (p + r₀)`, `r₀ ≥ 0`, on `(0, V]`, provided `r₀ > 0` or there
  is an ordinary buyer;
* `integral_anonymousReceipt_cons_valueLaw`: the expected receipt of a special buyer with an
  arbitrary probability law and independent curve buyers, at every price, in closed form.

In the source the curves have the Lemma 2 shape, `aᵢ` is the monopoly quantile of buyer `i` and
`Rᵢ/aᵢ` its monopoly price. With its special equal-revenue buyer and ordinary monopoly prices `vᵢ`,
Lemma 9 states strict increase for `1 < p < minᵢ vᵢ`. The results here use `0 < p ≤ V`, including
the cutoff, without assuming that the ordinary knots are maximizers. For `V ≤ 0` the
interval `(0, V]` is empty and the monotonicity statements say nothing.

At scale `0`, the CDF identity gives probability `1` below every price in the specified range
`(0, V]`. If `V ≤ 0` it imposes no condition. Point masses at `0` and at negative values also
satisfy the identity over all positive prices, so even then it does not identify their law.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 9 and its proof (Appendix C.2); Lemma 2 for the
shape of the curves.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private lemma equalRevenueFactor_pos {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) : 0 < p / (p + c) := by
  have : 0 < p + c := by linarith
  positivity

private lemma equalRevenueFactor_mono {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun p : ℝ => p / (p + c)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  simp only
  rw [div_le_div_iff₀ (by linarith) (by linarith : (0 : ℝ) < y + c)]
  nlinarith

private lemma equalRevenueGain_strictMono {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun p : ℝ => p * c / (p + c)) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith : (0 : ℝ) < y + c)]
  nlinarith [mul_pos hc hc]

private lemma equalRevenueGain_mono {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun p : ℝ => p * c / (p + c)) (Ioi 0) := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · intro x _ y _ _; simp
  · exact (equalRevenueGain_strictMono hc).monotoneOn

private lemma prod_equalRevenueFactor_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {p : ℝ}
    (hp : 0 < p) : 0 < ∏ i, p / (p + c i) :=
  Finset.prod_pos fun i _ => equalRevenueFactor_pos (hc i) hp

private lemma prod_equalRevenueFactor_mono {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    MonotoneOn (fun p : ℝ => ∏ i, p / (p + c i)) (Ioi 0) := by
  intro x hx y hy hxy
  exact Finset.prod_le_prod₀ (fun i _ => (equalRevenueFactor_pos (hc i) hx).le)
    (fun i _ => equalRevenueFactor_mono (hc i) hx hy hxy)

/-- The anonymous-pricing revenue of equal-revenue buyers with scales `c`. -/
private noncomputable def equalRevenueAP {n : ℕ} (c : Fin n → ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i, p / (p + c i))

private lemma equalRevenueAP_succ {n : ℕ} (c : Fin (n + 1) → ℝ) {p : ℝ} (hp : 0 < p)
    (hc0 : 0 ≤ c 0) :
    equalRevenueAP c p = equalRevenueAP (fun i => c i.succ) p +
      (∏ i : Fin n, p / (p + c i.succ)) * (p * c 0 / (p + c 0)) := by
  unfold equalRevenueAP
  rw [Fin.prod_univ_succ]
  have : 0 < p + c 0 := by linarith
  field_simp; ring

private theorem monotoneOn_equalRevenueAP : ∀ {n : ℕ} {c : Fin n → ℝ}, (∀ i, 0 ≤ c i) →
    MonotoneOn (equalRevenueAP c) (Ioi 0)
  | 0, c, _ => by intro x _ y _ _; simp [equalRevenueAP]
  | n + 1, c, hc => by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    rw [equalRevenueAP_succ c hx' (hc 0), equalRevenueAP_succ c hy' (hc 0)]
    have h1 := monotoneOn_equalRevenueAP (fun i => hc i.succ) hx hy hxy
    have h2 := prod_equalRevenueFactor_mono (fun i => hc i.succ) hx hy hxy
    have h3 := equalRevenueGain_mono (hc 0) hx hy hxy
    have hP := (prod_equalRevenueFactor_pos (fun i => hc i.succ) hx').le
    have hg : 0 ≤ y * c 0 / (y + c 0) :=
      div_nonneg (mul_nonneg hy'.le (hc 0)) (by linarith [hc 0])
    simp only at h2 h3
    nlinarith [mul_le_mul h2 h3 (div_nonneg (mul_nonneg hx'.le (hc 0)) (by linarith [hc 0]))
      (prod_equalRevenueFactor_pos (fun i => hc i.succ) hy').le]

private theorem strictMonoOn_equalRevenueAP : ∀ {n : ℕ} {c : Fin n → ℝ}, (∀ i, 0 ≤ c i) →
    (∃ i, 0 < c i) → StrictMonoOn (equalRevenueAP c) (Ioi 0)
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, c, hc, ⟨j, hj⟩ => by
    intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    rw [equalRevenueAP_succ c hx' (hc 0), equalRevenueAP_succ c hy' (hc 0)]
    have h2 := prod_equalRevenueFactor_mono (fun i => hc i.succ) hx hy hxy.le
    have hPx := prod_equalRevenueFactor_pos (fun i => hc i.succ) hx'
    have hPy := prod_equalRevenueFactor_pos (fun i => hc i.succ) hy'
    have hgx : 0 ≤ x * c 0 / (x + c 0) :=
      div_nonneg (mul_nonneg hx'.le (hc 0)) (by linarith [hc 0])
    simp only at h2
    rcases lt_or_eq_of_le (hc 0) with h0 | h0
    · -- the first buyer has positive scale
      have h1 := monotoneOn_equalRevenueAP (fun i => hc i.succ) hx hy hxy.le
      have h3 := equalRevenueGain_strictMono h0 hx hy hxy
      simp only at h3
      nlinarith [mul_le_mul_of_nonneg_right h2 hgx, mul_lt_mul_of_pos_left h3 hPy]
    · -- some later buyer has positive scale
      have hj0 : j ≠ 0 := by rintro rfl; rw [← h0] at hj; exact lt_irrefl _ hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have h1 := strictMonoOn_equalRevenueAP (fun i => hc i.succ) ⟨k, hj⟩ hx hy hxy
      rw [← h0]
      simp only [mul_zero, zero_div, add_zero]
      exact h1

/-- **Equal-revenue factors.** For scales `cᵢ ≥ 0`, the function `p ↦ p (1 - ∏ᵢ p/(p + cᵢ))` is
monotone on `(0, ∞)`. -/
theorem monotoneOn_mul_one_sub_prod_div {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    MonotoneOn (fun p : ℝ => p * (1 - ∏ i, p / (p + c i))) (Ioi 0) :=
  monotoneOn_equalRevenueAP hc

/-- **Equal-revenue factors, strict.** For scales `cᵢ ≥ 0` with some `cᵢ > 0`, the function
`p ↦ p (1 - ∏ᵢ p/(p + cᵢ))` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_mul_one_sub_prod_div {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hpos : ∃ i, 0 < c i) :
    StrictMonoOn (fun p : ℝ => p * (1 - ∏ i, p / (p + c i))) (Ioi 0) :=
  strictMonoOn_equalRevenueAP hc hpos

/-- **Lemma 9, monotonicity.** Let buyers `0, …, n - 1` have independent probability laws `μ i`
whose left CDFs are `(μ i).real (Iio p) = p / (p + cᵢ)` at every price `p ∈ (0, V]`, with scales
`cᵢ ≥ 0`, some `cᵢ > 0`. Then the expected receipt of the common posted price `p`,
`∫ anonymousReceipt p ∂(Measure.pi μ)`, is strictly increasing in `p ∈ (0, V]`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Lemma 9 (proof in Appendix C.2).
With its special equal-revenue buyer and ordinary monopoly prices `vᵢ`, the paper states strict
increase for `1 < p < minᵢ vᵢ`. Here the price range is `0 < p ≤ V`, including `V`, under the stated
local strict-refusal probabilities. -/
theorem strictMonoOn_integral_anonymousReceipt_of_real_Iio {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hpos : ∃ i, 0 < c i)
    {V : ℝ} (hF : ∀ i, ∀ p ∈ Ioc 0 V, (μ i).real (Iio p) = p / (p + c i)) :
    StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) (Ioc 0 V) := by
  intro x hx y hy hxy
  simp only [expectedAnonymousRevenue_eq]
  have ex : ∏ i, (μ i).real (Iio x) = ∏ i, x / (x + c i) :=
    Finset.prod_congr rfl fun i _ => hF i x hx
  have ey : ∏ i, (μ i).real (Iio y) = ∏ i, y / (y + c i) :=
    Finset.prod_congr rfl fun i _ => hF i y hy
  rw [ex, ey]
  exact strictMonoOn_mul_one_sub_prod_div hc hpos hx.1 hy.1 hxy

/-- **A linear-tail curve below its cutoff price.** Let `r` be continuous on `[0, 1]`
with `r 0 ≥ 0`, linear from `(a, r a)` to `(1, 0)` on `[a, 1]`, with `0 < a < 1` and `r a > 0`.
At a price `p ∈ (0, r a / a]`, the supremum of quantiles `q ∈ [0,1]` with `p q ≤ r q` is
`sellQuantile r p = r a / ((1 - a) p + r a)`. This statement is about a curve, not a sale
probability for an arbitrary value law. -/
theorem sellQuantile_of_linearTail {r : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1)
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) (hRpos : 0 < r a) {p : ℝ}
    (hp : 0 < p) (hpv : p ≤ r a / a) : sellQuantile r p = r a / ((1 - a) * p + r a) := by
  have h1a : 0 < 1 - a := by linarith
  have hr1 : r 1 = 0 := by rw [hlin 1 ⟨ha1.le, le_rfl⟩]; ring
  set s := sellQuantile r p
  have hs : s ∈ sellSet r p := sellQuantile_mem hc h0 p
  have hsa : a ≤ s := le_csSup (bddAbove_sellSet p)
    ⟨⟨ha0.le, ha1.le⟩, by rw [le_div_iff₀ ha0] at hpv; linarith⟩
  have hs1 : s < 1 := by
    rcases eq_or_lt_of_le hs.1.2 with h | h
    · exfalso; have := hs.2; rw [h, hr1] at this; linarith
    · exact h
  have hps : p * s = r a * (1 - s) / (1 - a) := by
    rw [mul_sellQuantile_eq hc h0 hs1]; exact hlin s ⟨hsa, hs.1.2⟩
  have hd : 0 < (1 - a) * p + r a := by nlinarith
  rw [eq_div_iff hd.ne']
  field_simp at hps
  nlinarith

/-- **The law of a linear-tail curve below its cutoff price.** Let `r` be continuous and
concave on `[0,1]`, with `r 0 ≥ 0` and a linear tail from `(a, r a)` to `(1,0)`, where
`0 < a < 1` and `r a > 0`. The probability law `valueLaw r` puts mass `p / (p + r a / (1 - a))`
strictly below every price `p ∈ (0, r a / a]`. Thus a bid exactly at the price is not a refusal. -/
theorem real_Iio_valueLaw_of_linearTail {r : ℝ → ℝ} {a : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1)
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) (hRpos : 0 < r a) {p : ℝ}
    (hp : 0 < p) (hpv : p ≤ r a / a) :
    (valueLaw r).real (Iio p) = p / (p + r a / (1 - a)) := by
  rw [valueLaw_real_Iio hr hc h0, sellQuantile_of_linearTail hc h0 ha0 ha1 hlin hRpos hp hpv]
  have h1a : 0 < 1 - a := by linarith
  have hd : 0 < (1 - a) * p + r a := by nlinarith
  field_simp
  ring

/-- **Monotonicity below the cutoff prices.** Let buyers `0, …, n - 1` (`n ≥ 1`) have independent
laws `valueLaw (r i)`, where each `r i` is continuous and concave on `[0, 1]`, `r i 0 ≥ 0`, and
linear from `(a i, r i (a i))` to `(1, 0)` with `0 < a i < 1` and `r i (a i) > 0`. If `V` is at most
every cutoff price `r i (a i) / a i`, the expected receipt of the common posted price is strictly
increasing on `(0, V]`. Nothing is assumed about where `r i` is largest; for `V ≤ 0` the interval
is empty.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Lemma 9 (proof in Appendix C.2).
With its special equal-revenue buyer and ordinary monopoly prices `vᵢ`, the paper states strict
increase for `1 < p < minᵢ vᵢ`. The ordinary buyers here have linear curve tails; for them the
comparison
holds on `0 < p ≤ V`, with no maximizing-knot hypothesis. -/
theorem strictMonoOn_integral_anonymousReceipt_of_linearTail {n : ℕ} (hn : 0 < n)
    {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i)
    (ha1 : ∀ i, a i < 1) (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hRpos : ∀ i, 0 < r i (a i)) {V : ℝ} (hV : ∀ i, V ≤ r i (a i) / a i) :
    StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi fun i => valueLaw (r i))
      (Ioc 0 V) :=
  strictMonoOn_integral_anonymousReceipt_of_real_Iio _ (c := fun i => r i (a i) / (1 - a i))
    (fun i => div_nonneg (hRpos i).le (by linarith [ha1 i]))
    ⟨⟨0, hn⟩, div_pos (hRpos _) (by linarith [ha1 ⟨0, hn⟩])⟩
    fun i p hp => real_Iio_valueLaw_of_linearTail (hr i) (hc i) (h0 i) (ha0 i) (ha1 i) (hlin i)
      (hRpos i) hp.1 (hp.2.trans (hV i))

/-- **Lemma 9 with a special buyer.** Take `n` independent ordinary buyers with
laws `valueLaw (r i)`. Each curve is continuous and concave on `[0,1]`, starts nonnegative,
and is linear from its positive knot at `0 < a i < 1` to `(1,0)`. Add an independent buyer
with probability law `μ₀` satisfying `Pr[V₀ < p] = p / (p + r₀)` for `p ∈ (0, V]`, `r₀ ≥ 0`.
If `r₀ > 0` or there is
at least one ordinary buyer, the expected receipt of the common posted price is strictly increasing
on `(0, V]` for every `V` at most every cutoff price `r i (a i) / a i`. For `r₀ = 0` the hypothesis
on `μ₀` gives probability `1` below each price in that interval. If `V ≤ 0`, the condition and
the strict monotonicity assertion are both vacuous.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Lemma 9 (proof in Appendix C.2).
With its special equal-revenue buyer and ordinary monopoly prices `vᵢ`, the paper states strict
increase for `1 < p < minᵢ vᵢ`. The paper takes the ordinary knots to be monopoly quantiles.
Here the
mixed-family comparison holds for `0 < p ≤ V`, including the cutoff, under the stated local CDF
and linear-tail hypotheses. -/
theorem strictMonoOn_integral_anonymousReceipt_cons_of_linearTail {n : ℕ} (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1)
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hRpos : ∀ i, 0 < r i (a i)) (hpos : 0 < r₀ ∨ 0 < n) {V : ℝ}
    (hV : ∀ i, V ≤ r i (a i) / a i) (hF₀ : ∀ p ∈ Ioc 0 V, μ₀.real (Iio p) = p / (p + r₀)) :
    StrictMonoOn (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ)) (Ioc 0 V) := by
  have hprob : ∀ i, IsProbabilityMeasure
      ((Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ‹IsProbabilityMeasure μ₀›
    · simp only [Fin.cons_succ]; infer_instance
  refine strictMonoOn_integral_anonymousReceipt_of_real_Iio _
    (c := Fin.cons r₀ fun i => r i (a i) / (1 - a i)) (fun i => ?_) ?_ (fun i p hp => ?_)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hr₀
    · simp only [Fin.cons_succ]
      exact div_nonneg (hRpos j).le (by linarith [ha1 j])
  · rcases hpos with h | h
    · exact ⟨0, by simpa using h⟩
    · refine ⟨Fin.succ ⟨0, h⟩, ?_⟩
      simp only [Fin.cons_succ]
      exact div_pos (hRpos _) (by linarith [ha1 ⟨0, h⟩])
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hF₀ p hp
    · simp only [Fin.cons_succ]
      exact real_Iio_valueLaw_of_linearTail (hr j) (hc j) (h0 j) (ha0 j) (ha1 j) (hlin j)
        (hRpos j) hp.1 (hp.2.trans (hV j))

/-- **The expected receipt with a special buyer and curve buyers.** Let `n + 1` independent
buyers have probability laws on `ℝ`: buyer `0` an arbitrary probability law `μ₀`, and buyer
`i + 1` the law `valueLaw (r i)` of a curve `r i` continuous and concave on `[0, 1]` with
`r i 0 ≥ 0`. At every real common price `p`, ties accepting, the expected receipt is
`p * (1 - μ₀((-∞, p)) * ∏ i, (1 - sellQuantile (r i) p))`: buyer `i + 1` accepts `p` with
probability `sellQuantile (r i) p`, the largest `q ∈ [0, 1]` with `p q ≤ r i q`. The special law
enters only through its mass strictly below `p`; it may have atoms, including one at `p`.

Derivation: `expectedAnonymousRevenue_eq` gives the product of strict refusal probabilities;
`valueLaw_real_Iio` identifies each ordinary factor. No equal-revenue form for `μ₀` is needed. -/
theorem integral_anonymousReceipt_cons_valueLaw {n : ℕ} (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] (r : Fin n → ℝ → ℝ) (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ r i 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) =
        p * (1 - μ₀.real (Iio p) * ∏ i, (1 - sellQuantile (r i) p)) := by
  have hprob : ∀ i, IsProbabilityMeasure
      ((Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ‹IsProbabilityMeasure μ₀›
    · simp only [Fin.cons_succ]; infer_instance
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 3
  exact Finset.prod_congr rfl fun i _ => valueLaw_real_Iio (hr i) (hc i) (h0 i) p

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
