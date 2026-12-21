/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform
import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit
import Mathlib.Topology.MetricSpace.Sequences
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.OneStep

open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing (apCurve eventually_apCurve_lt
  eventually_raise_feasible eventually_tail)

@[expose] public section

/-! # Expected receipt of a common posted price under limits of revenue curves

Independent buyers `i` have the value laws `valueLaw rᵢ` of revenue curves `rᵢ`, continuous and
concave on `[0, 1]` with `rᵢ(0) ≥ 0`. The expected receipt of a common posted price `p`, with ties
accepting, is `∫ anonymousReceipt p ∂(Measure.pi (fun i => valueLaw rᵢ))`.

* `eventually_integral_anonymousReceipt_lt_add` (upper semicontinuity): if the curves `Rₙᵢ → rᵢ`
  uniformly on `[0, 1]` and prices `Pₙ → p > 0`, then for every `ε > 0` the receipt of `Pₙ` under
  the laws of `Rₙ` is eventually below the receipt of `p` under the laws of `r` plus `ε`: the limit
  superior along the sequence is at most the value at the limit, which may be strictly larger.
* `exists_eventually_integral_anonymousReceipt_lt_one` (tail): if `∑ᵢ rᵢ(0) < 1` and `R_Δ → r`
  uniformly along a filter, there is `M > 0` such that eventually every price `p ≥ M` has receipt
  below `1`.
* `eventually_integral_anonymousReceipt_le_one` (small raises stay feasible): if, in addition, the
  receipt under `r` is below `1` at every price `≥ v₀` and the receipts under `R_Δ` are at most `1`
  on `(1, v₀]` for small `Δ > 0`, then for small `Δ > 0` every finite price `p > 1` has receipt at
  most `1`. Nothing is stated about prices at infinity or about limits of receipts.
* `integral_anonymousReceipt_mono`: for a price `p ≥ 0` (negative prices are not covered), the
  receipt is monotone under pointwise domination of the curves.

The values `rᵢ(0)` are endpoint revenues, `rᵢ(0) = lim_{p → ∞} p Pr[vᵢ ≥ p]`, not probability
masses; they enter only through `∑ᵢ rᵢ(0) < 1`. Nothing is assumed or claimed about attainment of a
supremum.

The proofs rewrite each receipt as `p (1 - ∏ᵢ (1 - sellQuantile rᵢ p))`
(`expectedAnonymousRevenue_eq` and `valueLaw_real_Iio`) and argue on that scalar form, which is
kept as a private intermediate: the uniform bounds on the selling quantiles and the union bound
that carry the limits are statements about it, so the rewriting identifies the receipt with it but
does not remove that work.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3 (Case I.1, the one-step argument).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## Small raises stay feasible away from `β` -/

section Raise

variable {N : ℕ} {rr : Fin N → ℝ → ℝ} {R : ℝ → Fin N → ℝ → ℝ}

end Raise

private lemma integral_eq_apCurve {N : ℕ} (rr : Fin N → ℝ → ℝ)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) = apCurve rr p := by
  rw [expectedAnonymousRevenue_eq]
  unfold apCurve
  congr 2
  exact Finset.prod_congr rfl fun i _ => valueLaw_real_Iio (hr i) (hc i) (h0 i) p

/-- **Receipt change when replacing one buyer's curve.** Let `rr : Fin N → ℝ → ℝ` and `f : ℝ →
ℝ` be concave and continuous on `[0, 1]` with nonnegative values at `0`. In the original
instance the buyers' values are independent with laws `valueLaw (rr i)`. In the replacement
instance they are again independent, with buyer `k` now having law `valueLaw f` and all other
laws unchanged. Replacing buyer `k`'s curve by `f` changes the expected anonymous-pricing
receipt at price `p` by `p * (∏ i ∈ univ.erase k, (1 - sellQuantile (rr i) p)) * (sellQuantile f
p - sellQuantile (rr k) p)`. -/
theorem integral_anonymousReceipt_update_sub {N : ℕ} (rr : Fin N → ℝ → ℝ)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hfc : ContinuousOn f (Icc 0 1)) (hf0 : 0 ≤ f 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (Function.update rr k f i)) -
        ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) =
      p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) *
        (sellQuantile f p - sellQuantile (rr k) p) := by
  have hu : ∀ i, ConcaveOn ℝ (Icc 0 1) (Function.update rr k f i) ∧
      ContinuousOn (Function.update rr k f i) (Icc 0 1) ∧ 0 ≤ Function.update rr k f i 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; exact ⟨hf, hfc, hf0⟩
    · simp only [Function.update_of_ne hik]; exact ⟨hr i, hc i, h0 i⟩
  rw [integral_eq_apCurve _ (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2),
    integral_eq_apCurve rr hr hc h0]
  unfold apCurve
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i => 1 - sellQuantile (rr i) p) (Finset.mem_univ k)]
  have : ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (Function.update rr k f i) p) =
      ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  ring

/-- **Upper semicontinuity of the expected receipt.** Let `rᵢ` and `Rₙᵢ` be continuous and concave
on `[0, 1]` with nonnegative values at `0`, `Rₙᵢ → rᵢ` uniformly on `[0, 1]` for each `i`, and
`Pₙ → p > 0`. For every `ε > 0`, eventually the expected receipt of `Pₙ` for independent buyers
with laws `valueLaw (Rₙᵢ)` is less than that of `p` with laws `valueLaw rᵢ`, plus `ε`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3 (Case I.1 raises one curve via a tangent line; this joint upper-semicontinuity bound for
arbitrary uniformly convergent curves and moving prices is derived here). -/
theorem eventually_integral_anonymousReceipt_lt_add {N : ℕ} {ι : Type*} {l : Filter ι}
    {R : ι → Fin N → ℝ → ℝ} {P : ι → ℝ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n i q - rr i q| < ε)
    (hRr : ∀ n i, ConcaveOn ℝ (Icc 0 1) (R n i)) (hR0 : ∀ n i, 0 ≤ R n i 0)
    (hRc : ∀ n i, ContinuousOn (R n i) (Icc 0 1)) {p : ℝ} (hp : 0 < p)
    (hP : Tendsto P l (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∫ v, anonymousReceipt (P n) v ∂Measure.pi (fun i => valueLaw (R n i)) <
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) + ε := by
  filter_upwards [eventually_apCurve_lt hc h0 hR hR0 hRc hp hP hε] with n hn
  rw [integral_eq_apCurve _ (hRr n) (hRc n) (hR0 n), integral_eq_apCurve _ hr hc h0]
  exact hn

/-- **High prices earn less than `1`.** Let `rᵢ` be continuous on `[0, 1]` with `∑ᵢ rᵢ(0) < 1`,
and let continuous concave curves `R_Δ i` with `R_Δ i 0 ≥ 0` converge to `rᵢ` uniformly on
`[0, 1]` along a filter. There is `M > 0` such that eventually every price `p ≥ M` has expected
receipt less than `1` for the laws `valueLaw (R_Δ i)`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3 and Lemma 10 (Lemma 10 gives the fixed-instance high-price limit `∑ᵢ rᵢ(0)`; this uniform
threshold `M` over a converging family is derived here). -/
theorem exists_eventually_integral_anonymousReceipt_lt_one {N : ℕ} {rr : Fin N → ℝ → ℝ}
    {R : ℝ → Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (htail : ∑ i, rr i 0 < 1) {l : Filter ℝ}
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in l, ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hRr : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i)) (hR0 : ∀ Δ i, 0 ≤ R Δ i 0)
    (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1)) :
    ∃ M > 0, ∀ᶠ Δ in l, ∀ p ≥ M,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) < 1 := by
  obtain ⟨M, hM0, hM⟩ := eventually_tail hc htail hR hR0 hRc
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hM] with Δ hΔ p hp
  rw [integral_eq_apCurve _ (hRr Δ) (hRc Δ) (hR0 Δ)]
  exact hΔ p hp

/-- **Small raises stay feasible.** Let `rᵢ` be continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0` and `∑ᵢ rᵢ(0) < 1`, with expected receipt less than `1` at every price `p ≥ v₀ > 0`.
Let continuous concave curves `R_Δ i` with `R_Δ i 0 ≥ 0` converge to `rᵢ` uniformly as `Δ → 0⁺`,
with receipts at most `1` on `(1, v₀]` for small `Δ > 0`. Then for small `Δ > 0` every
finite price `p > 1` has expected receipt at most `1`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3 (Case I.1, footnote 19 asserts feasible positive raises for that construction; this
sufficient condition for arbitrary uniform perturbations at finite prices `p > 1` is derived
here and does not construct a maximal feasible raise). -/
theorem eventually_integral_anonymousReceipt_le_one {N : ℕ} {rr : Fin N → ℝ → ℝ}
    {R : ℝ → Fin N → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0)
    (htail : ∑ i, rr i 0 < 1) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hstrict : ∀ p ≥ v₀, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε)
    (hRr : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i)) (hR0 : ∀ Δ i, 0 ≤ R Δ i 0)
    (hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1))
    (hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₀ →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1 := by
  have h := eventually_raise_feasible hc h0 htail hv₀
    (fun p hp => by rw [← integral_eq_apCurve _ hr hc h0]; exact hstrict p hp) hR hR0 hRc
    (by filter_upwards [hloc] with Δ hΔ p hp1 hpv
        rw [← integral_eq_apCurve _ (hRr Δ) (hRc Δ) (hR0 Δ)]; exact hΔ p hp1 hpv)
  filter_upwards [h] with Δ hΔ p hp
  rw [integral_eq_apCurve _ (hRr Δ) (hRc Δ) (hR0 Δ)]
  exact hΔ p hp

/-- Anonymous revenue is monotone in the curves. -/
private theorem apCurve_mono {N : ℕ} {rr ss : Fin N → ℝ → ℝ} (h0 : ∀ i, 0 ≤ rr i 0)
    (hle : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ ss i q) {p : ℝ} (hp : 0 ≤ p) :
    apCurve rr p ≤ apCurve ss p := by
  have hs0 : ∀ i, 0 ≤ ss i 0 := fun i => (h0 i).trans (hle i 0 ⟨le_rfl, zero_le_one⟩)
  have hle1 : ∀ i, sellQuantile (ss i) p ≤ 1 := fun i =>
    csSup_le ⟨0, zero_mem_sellSet (hs0 i) p⟩ fun q hq => hq.1.2
  have hmono : ∀ i, sellQuantile (rr i) p ≤ sellQuantile (ss i) p := fun i =>
    sellQuantile_mono (h0 i) (hle i) p
  unfold apCurve
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hp
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [hle1 i]) fun i _ => by linarith [hmono i]

/-- **Monotonicity of the expected receipt in the curves.** For curves `rᵢ ≤ sᵢ` on `[0, 1]`,
all continuous and concave there with `rᵢ(0) ≥ 0`, and a price `p ≥ 0`, the expected receipt of
`p` for the laws `valueLaw rᵢ` is at most that for the laws `valueLaw sᵢ`.

Source: motivated by Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3 (Case I.1(c) uses stochastic dominance for `OPT`; this weak comparison
showing anonymous posted-price receipts do not decrease at any price `p ≥ 0` is derived here). -/
theorem integral_anonymousReceipt_mono {N : ℕ} {rr ss : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (hs : ∀ i, ConcaveOn ℝ (Icc 0 1) (ss i))
    (hsc : ∀ i, ContinuousOn (ss i) (Icc 0 1))
    (hle : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, rr i q ≤ ss i q) {p : ℝ} (hp : 0 ≤ p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (ss i)) := by
  have hs0 : ∀ i, 0 ≤ ss i 0 := fun i => (h0 i).trans (hle i 0 ⟨le_rfl, zero_le_one⟩)
  rw [integral_eq_apCurve _ hr hc h0, integral_eq_apCurve _ hs hsc hs0]
  exact apCurve_mono h0 hle hp

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
