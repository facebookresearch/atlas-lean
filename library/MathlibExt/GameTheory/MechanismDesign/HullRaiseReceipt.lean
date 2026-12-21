/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.HullRaise
public import MathlibExt.GameTheory.MechanismDesign.ValueLawReceiptLimit
import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit

@[expose] public section

/-! # Case I.1, first bullet: a feasible raise of one buyer's intercept

Independent buyers `i` have the value laws `valueLaw rᵢ` of curves continuous and concave on
`[0, 1]` with `rᵢ(0) ≥ 0`; feasibility means that the expected receipt of every common posted price
`p > 1`, `∫ anonymousReceipt p ∂(Measure.pi fun i => valueLaw rᵢ)`, is at most `1`.

`exists_interceptHull_feasible`: let buyer `k` have the shape of Lemma 2 with peak quantile `a`,
a supporting line at `q₀ ∈ (0, 1)` meeting the axis strictly above `r_k(0)`, and `r_k(0) < r_k(a)`,
and let `1 < β < r_k(q₀)/q₀`. If the instance is feasible, earns strictly less than `1` at every
price above `β`, and `∑ᵢ rᵢ(0) < 1`, then some raised intercept `c > r_k(0)` keeps the instance
feasible when `r_k` is replaced by `interceptHull r_k c`, and the raised curve again has the
shape of Lemma 2 with the same `a`.

The proof raises by `Δ ↓ 0`: prices up to `r_k(q₀)/q₀` are unchanged (locality of the raise and of
the selling probability), high prices are controlled by `∑ᵢ rᵢ(0) < 1`, and the prices in between by
upper semicontinuity of the expected receipt and the strict bound above `β`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **Feasible positive intercept raise at a supporting point (Case I.1, first bullet).** Let
`N` independent buyers have laws `valueLaw (rr i)` where every `rr i` is concave and continuous
on `[0, 1]` with `rr i 0 ≥ 0` and `∑ i, rr i 0 < 1`. Suppose buyer `k` has the Lemma 2 shape
with knot `a ∈ (0, 1)` (monotone on `[0, a]`, linear from `(a, rr k a)` to `(1, 0)`), `q₀ ∈ (0, 1)`
satisfies `rr k 0 < supportIntercept (rr k) q₀`, `rr k 0 < rr k a`, `1 < β < rr k q₀ / q₀`, the
expected anonymous receipt is at most `1` at every finite price `p > 1` and strictly below `1` at
every price `p > β`. Then there exists `c > rr k 0` such that replacing `rr k` by
`interceptHull (rr k) c` preserves expected receipt `≤ 1` at every finite price `p > 1` and keeps
the Lemma 2 shape with the same knot `a`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1 (first bullet; this finite-price sufficiency theorem for
arbitrary regular companions is derived here). -/
theorem exists_interceptHull_feasible {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a)) {q₀ β : ℝ}
    (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hint : rr k 0 < supportIntercept (rr k) q₀)
    (hra : rr k 0 < rr k a) (hβ : 1 < β) (hβv : β < rr k q₀ / q₀)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (htail : ∑ i, rr i 0 < 1) :
    ∃ c > rr k 0, (∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (Function.update rr k (interceptHull (rr k) c) i)) ≤ 1) ∧
      ConcaveOn ℝ (Icc 0 1) (interceptHull (rr k) c) ∧
      ContinuousOn (interceptHull (rr k) c) (Icc 0 1) ∧ 0 ≤ interceptHull (rr k) c 0 ∧
      MonotoneOn (interceptHull (rr k) c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull (rr k) c q = interceptHull (rr k) c a * (1 - q) / (1 - a) := by
  set Δ₀ := min (supportIntercept (rr k) q₀ - rr k 0) (rr k a - rr k 0)
  have hΔ₀ : 0 < Δ₀ := lt_min (by linarith) (by linarith)
  set good : ℝ → Prop := fun Δ => 0 < Δ ∧ Δ ≤ Δ₀
  have hgood : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), good Δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hΔ₀)] with Δ h1 h2
    exact ⟨h1, h2.le⟩
  have hintΔ : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ supportIntercept (rr k) q₀ := fun hΔ => by
    linarith [hΔ.2, min_le_left (supportIntercept (rr k) q₀ - rr k 0) (rr k a - rr k 0)]
  have hcaΔ : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ rr k a := fun hΔ => by
    linarith [hΔ.2, min_le_right (supportIntercept (rr k) q₀ - rr k 0) (rr k a - rr k 0)]
  classical
  set R : ℝ → Fin N → ℝ → ℝ := fun Δ =>
    if good Δ then Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) else rr
  have hRgood : ∀ {Δ}, good Δ →
      R Δ = Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) := fun hΔ => ite_eq_left hΔ
  set v₀ := rr k q₀ / q₀
  have hv₀ : 0 < v₀ := by linarith
  have hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1,
      |R Δ i q - rr i q| < ε := by
    intro i ε hε
    filter_upwards [hgood, nhdsWithin_le_nhds (gt_mem_nhds hε)] with Δ hΔ hΔε q hq
    rw [hRgood hΔ]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have h1 := le_interceptHull (c := rr i 0 + Δ) (hc i) hq
      have h2 := interceptHull_le_add (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin
        (c := rr i 0 + Δ) (by linarith [hΔ.1]) hq
      rw [abs_lt]; constructor <;> linarith
    · rw [Function.update_of_ne hik]; simpa using hε
  have hprops : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i) ∧ 0 ≤ R Δ i 0 ∧
      ContinuousOn (R Δ i) (Icc 0 1) := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact ⟨concaveOn_interceptHull (hc i),
          (h0 i).trans (le_interceptHull (hc i) ⟨le_rfl, zero_le_one⟩),
          continuousOn_interceptHull (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin hq₀
            (by linarith [hΔ.1]) (hintΔ hΔ)⟩
      · rw [Function.update_of_ne hik]; exact ⟨hr i, h0 i, hc i⟩
    · simp only [R, ite_eq_right hΔ]; exact ⟨hr i, h0 i, hc i⟩
  have hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₀ →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1 := by
    filter_upwards [hgood] with Δ hΔ p hp hpv
    refine le_of_eq_of_le ?_ (hfeas p hp)
    rw [expectedAnonymousRevenue_eq, expectedAnonymousRevenue_eq]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hRgood hΔ]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have hsell : q₀ ≤ sellQuantile (rr i) p := by
        refine le_csSup (bddAbove_sellSet p) ⟨⟨hq₀.1.le, hq₀.2.le⟩, ?_⟩
        have := mul_le_mul_of_nonneg_right hpv hq₀.1.le
        simp only [v₀] at this
        rwa [div_mul_cancel₀ _ hq₀.1.ne'] at this
      exact real_Iio_valueLaw_eq_of_eqOn_Icc (hr i) (hc i) (h0 i) (concaveOn_interceptHull (hc i))
        (continuousOn_interceptHull (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin hq₀
          (by linarith [hΔ.1]) (hintΔ hΔ))
        (fun q hq => le_interceptHull (hc i) hq)
        (fun q hq => interceptHull_eq_of_le_supportIntercept (hr i) (hc i) (h0 i) ha0 ha1 hmono
          hlin hq₀ (hintΔ hΔ) hq) hsell
    · rw [Function.update_of_ne hik]
  have hev := eventually_integral_anonymousReceipt_le_one hr hc h0 htail hv₀
    (fun p hp => hstrict p (lt_of_lt_of_le hβv hp)) hR (fun Δ i => (hprops Δ i).1)
    (fun Δ i => (hprops Δ i).2.1) (fun Δ i => (hprops Δ i).2.2) hloc
  obtain ⟨Δ, hΔ, hfΔ⟩ := (hgood.and hev).exists
  refine ⟨rr k 0 + Δ, by linarith [hΔ.1], fun p hp => ?_,
    interceptHull_shape (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hq₀ (by linarith [hΔ.1])
      (hintΔ hΔ) (hcaΔ hΔ)⟩
  have := hfΔ p hp
  rwa [hRgood hΔ] at this

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
