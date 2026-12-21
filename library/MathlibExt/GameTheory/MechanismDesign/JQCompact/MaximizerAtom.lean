/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQCompact.MaximizerSellers
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit

@[expose] public section

/-! # No atom at the binding price

The family of `JQCompact.Chop`: base curves `rᵢ` continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, `0 < aᵢ < 1`
(the shape of Lemma 2), a special buyer with endpoint revenue `r₀ ≥ 0`, and parameters
`xᵢ = (cᵢ, dᵢ)`. The instance at `x` is `chopLaws x`: the value law of `(r₀ + ∑ dᵢ)(1 - q)` and the
value laws of `hullChop rᵢ aᵢ cᵢ dᵢ`. `F(p)` denotes the expected receipt of the common posted
price `p`, `∫ anonymousReceipt p ∂(Measure.pi (chopLaws x))`; (C0) is `F(p) ≤ 1` at every finite
price `p > 1`. Prices `β` below are finite; nothing is assumed or concluded about `β = ∞`. The
strict endpoint-revenue condition `(r₀ + ∑ dᵢ) + ∑ᵢ gᵢ(0) < 1` (`gᵢ = hullChop rᵢ aᵢ cᵢ dᵢ`) is a
separate hypothesis wherever it is used, not part of (C0).

* `exists_one_lt_integral_anonymousReceipt_of_atom` (generic, over curve laws): if `F(β) = 1` at a
  finite `β > 1` and buyer `k` sells along `r_k(q) = β q` on `[0, Q]`, `0 < Q < 1` (zero
  intercept: an atom of mass `Q` at `β`) with right derivative `β` at `Q` (no kink), some finite
  price `p ∈ (1, β)` has `F(p) > 1`.
* `exists_interceptHull_feasible_of_atom` (generic): with a kink `∂₊r_k(Q) < β` instead, under
  the receipt hypotheses of the first bullet, a raise of buyer `k`'s intercept keeps (C0).
* `pos_intercept_of_seller_of_isLexMax`: at the maximizer, with `F(β) = 1`, `F < 1` above `β`
  and the strict endpoint condition, every buyer accepting `β` with positive probability has
  `gₖ(0) > 0`: its value law has no atom at `β`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.2 (Analysis I).
-/

open MeasureTheory Set Filter Topology Asymptotics
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- Selling probabilities are antitone in the price. -/
private lemma sellQuantile_anti {f : ℝ → ℝ} (h0 : 0 ≤ f 0) {p p' : ℝ} (hpp : p ≤ p') :
    sellQuantile f p' ≤ sellQuantile f p :=
  csSup_le_csSup (bddAbove_sellSet p) ⟨0, zero_mem_sellSet h0 p'⟩ fun _ hq =>
    ⟨hq.1, le_trans (mul_le_mul_of_nonneg_right hpp hq.1.1) hq.2⟩

/-- The receipt of curve laws, split at buyer `k`. -/
private lemma receipt_split {N : ℕ} (rr : Fin N → ℝ → ℝ) (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) =
      p * (1 - (1 - sellQuantile (rr k) p) *
        ∏ j ∈ Finset.univ.erase k, (1 - sellQuantile (rr j) p)) := by
  rw [expectedAnonymousRevenue_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 3
  · exact valueLaw_real_Iio (hr k) (hc k) (h0 k) p
  · exact Finset.prod_congr rfl fun i _ => valueLaw_real_Iio (hr i) (hc i) (h0 i) p

private lemma prod_erase_mem {N : ℕ} (rr : Fin N → ℝ → ℝ) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (p : ℝ) :
    ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2],
    Finset.prod_le_one₀ (fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2])
      (fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.1])⟩

/-- **A zero-intercept seller without a kink violates feasibility below `β`.** Let independent
buyers have value laws `valueLaw (rr j)` for curves `rr j` concave and continuous on `[0, 1]`
with `rr j 0 ≥ 0`, and expected anonymous receipt `1` at a finite `β > 1`. If buyer `k` has `0 <
Q < 1`, `sellQuantile (rr k) β = Q`, `rr k q = β * q` on `[0, Q]`, and right derivative
`HasDerivWithinAt (rr k) β (Ioi Q) Q`, then there exists `p ∈ (1, β)` with expected anonymous
receipt strictly greater than `1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 (Analysis I). -/
theorem exists_one_lt_integral_anonymousReceipt_of_atom {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j)) (hc : ∀ j, ContinuousOn (rr j) (Icc 0 1))
    (h0 : ∀ j, 0 ≤ rr j 0) {k : Fin N} {β Q : ℝ} (hβ : 1 < β) (hQ : 0 < Q) (hQ1 : Q < 1)
    (hsell : sellQuantile (rr k) β = Q) (haff : ∀ q ∈ Icc 0 Q, rr k q = β * q)
    (hder : HasDerivWithinAt (rr k) β (Ioi Q) Q)
    (hAPβ : ∫ v, anonymousReceipt β v ∂Measure.pi (fun i => valueLaw (rr i)) = 1) :
    ∃ p, 1 < p ∧ p < β ∧
      1 < ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) := by
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have hQne : Q ≠ 0 := hQ.ne'
  set G : ℝ → ℝ := fun p => ∏ j ∈ Finset.univ.erase k, (1 - sellQuantile (rr j) p) with hGdef
  have hGmono : ∀ {p p' : ℝ}, p ≤ p' → G p ≤ G p' := by
    intro p p' hpp
    refine Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (sellQuantile_mem (hc j) (h0 j) p).1.2)
      (fun j _ => ?_)
    have := sellQuantile_anti (h0 j) hpp
    linarith
  -- `G(β) > 0` from `AP(β) = 1`
  have hsplitβ := receipt_split rr hr hc h0 k β
  change _ = β * (1 - (1 - sellQuantile (rr k) β) * G β) at hsplitβ
  rw [hAPβ, hsell] at hsplitβ
  set Gβ := G β with hGβdef
  have h1 : β * ((1 - Q) * Gβ) = β - 1 := by linarith
  have hGβeq : (1 - Q) * Gβ = 1 - 1 / β := by
    calc (1 - Q) * Gβ = β * ((1 - Q) * Gβ) / β := (mul_div_cancel_left₀ _ hβne).symm
      _ = (β - 1) / β := by rw [h1]
      _ = 1 - 1 / β := by rw [sub_div, div_self hβne]
  have hGβpos : 0 < Gβ := by
    have hb1 : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ
    have hpos : 0 < (1 - Q) * Gβ := by rw [hGβeq]; linarith
    by_contra hle
    push Not at hle
    nlinarith
  have hGne : Gβ ≠ 0 := hGβpos.ne'
  -- the little-o bound at `Q` with `ε = β² Q Gβ / 4`
  set ε := β ^ 2 * Q * Gβ / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hlo := (hasDerivWithinAt_iff_isLittleO.mp hder).bound hε
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlo
  set h := u - Q with hhdef
  have hh : 0 < h := by simp only [hhdef]; linarith [mem_Ioi.mp hu]
  have hbound : ∀ t, 0 < t → t < h → β * Q + β * t - ε * t ≤ rr k (Q + t) := by
    intro t ht hth
    have hmem : Q + t ∈ Ioo Q u := ⟨by linarith, by simp only [hhdef] at hth; linarith⟩
    have h' : ‖rr k (Q + t) - rr k Q - (Q + t - Q) • β‖ ≤ ε * ‖Q + t - Q‖ := hsub hmem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, haff Q ⟨hQ.le, le_rfl⟩,
      show Q + t - Q = t by ring, abs_of_pos ht] at h'
    linarith [(abs_le.mp h').1]
  -- the price `β - η`
  set η := min (min (β / 2) ((β - 1) / 2)) (min (ε * h / (2 * Q)) (ε * (1 - Q) / (2 * Q)))
    with hηdef
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by positivity) (div_pos (mul_pos hε (by linarith)) (by positivity)))
  have hη1 : η ≤ β / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (β - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ ε * h / (2 * Q) := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ ε * (1 - Q) / (2 * Q) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hη3 hη4
  set t := η * Q / ε with htdef
  have ht : 0 < t := by positivity
  have hεt : ε * t = η * Q := by simp only [htdef]; field_simp
  have hth : t < h := by
    simp only [htdef]
    rw [div_lt_iff₀ hε]
    nlinarith [mul_pos hε hh]
  have htQ : Q + t ≤ 1 := by
    have : t ≤ (1 - Q) / 2 := by
      simp only [htdef]
      rw [div_le_iff₀ hε]
      nlinarith
    linarith
  -- `Q + t` sells at `β - η`
  have hsellt : Q + t ≤ sellQuantile (rr k) (β - η) := by
    refine le_csSup (bddAbove_sellSet _) ⟨⟨by linarith, htQ⟩, ?_⟩
    have hb := hbound t ht hth
    nlinarith [mul_pos hη ht]
  -- revenue at `β - η` exceeds `1`
  have hp : 1 < β - η := by linarith
  have hsplit := receipt_split rr hr hc h0 k (β - η)
  change _ = (β - η) * (1 - (1 - sellQuantile (rr k) (β - η)) * G (β - η)) at hsplit
  have hsk1 : sellQuantile (rr k) (β - η) ≤ 1 := (sellQuantile_mem (hc k) (h0 k) _).1.2
  have hGle : G (β - η) ≤ Gβ := hGmono (by linarith)
  have hlow : (β - η) * (1 - (1 - (Q + t)) * Gβ) ≤
      ∫ v, anonymousReceipt (β - η) v ∂Measure.pi (fun i => valueLaw (rr i)) := by
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hA : (1 - sellQuantile (rr k) (β - η)) * G (β - η) ≤ (1 - (Q + t)) * Gβ :=
      calc (1 - sellQuantile (rr k) (β - η)) * G (β - η)
          ≤ (1 - sellQuantile (rr k) (β - η)) * Gβ :=
            mul_le_mul_of_nonneg_left hGle (by linarith)
        _ ≤ (1 - (Q + t)) * Gβ := mul_le_mul_of_nonneg_right (by linarith) hGβpos.le
    linarith
  have he : 1 - (1 - (Q + t)) * Gβ = 1 / β + t * Gβ := by linarith [hGβeq]
  have hval : (β - η) * (1 - (1 - (Q + t)) * Gβ) = (β - η) / β + (β - η) * (t * Gβ) := by
    rw [he]; ring
  have htG : t * Gβ = 4 * η / β ^ 2 := by
    simp only [htdef, hεdef]; field_simp
  have hgain : 1 < (β - η) / β + (β - η) * (t * Gβ) := by
    rw [htG]
    have e1 : (β - η) / β = 1 - η / β := by rw [sub_div, div_self hβne]
    have e2 : 2 * η / β ≤ (β - η) * (4 * η / β ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ hβ0 (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hη.le hβ0.le) (by linarith : (0 : ℝ) ≤ β - 2 * η)]
    have e3 : 0 < η / β := div_pos hη hβ0
    have e4 : 2 * η / β = 2 * (η / β) := by ring
    linarith
  exact ⟨β - η, hp, by linarith, by linarith⟩


set_option maxHeartbeats 400000 in
-- the window and raise bounds unfold several products of selling probabilities at once
/-- **A zero-intercept seller with a kink admits a feasible intercept raise.** Let independent
buyers have value laws `valueLaw (rr i)` for curves concave and continuous on `[0, 1]` with `rr
i 0 ≥ 0`, expected anonymous receipt `F ≤ 1` on `(1, ∞)`, `F(β) = 1` at `β > 1`, `F < 1` on `(β,
∞)`, and `∑ i, rr i 0 < 1`. Suppose buyer `k` has `0 < a < 1`, is monotone on `[0, a]`, linear
`(rr k a) * (1 - q) / (1 - a)` on `[a, 1]`, `rr k 0 < rr k a`, `0 < Q < 1`, `sellQuantile (rr k)
β = Q`, `rr k q = β * q` on `[0, Q]`, and kink `rightSlope (rr k) Q < β`. Then some `c > rr k 0`
gives an intercept hull `interceptHull (rr k) c` preserving `F ≤ 1` on `(1, ∞)`, concavity,
continuity, nonnegative intercept, monotonicity on `[0, a]`, and the same linear-tail formula on
`[a, 1]`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 (Analysis I). -/
theorem exists_interceptHull_feasible_of_atom {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a)) {Q β : ℝ}
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (hsell : sellQuantile (rr k) β = Q)
    (haff : ∀ q ∈ Icc 0 Q, rr k q = β * q) (hkink : rightSlope (rr k) Q < β)
    (hra : rr k 0 < rr k a) (hβ : 1 < β)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hAPβ : ∫ v, anonymousReceipt β v ∂Measure.pi (fun i => valueLaw (rr i)) = 1)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (htail : ∑ i, rr i 0 < 1) :
    ∃ c > rr k 0, (∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (Function.update rr k (interceptHull (rr k) c) i)) ≤ 1) ∧
      ConcaveOn ℝ (Icc 0 1) (interceptHull (rr k) c) ∧
      ContinuousOn (interceptHull (rr k) c) (Icc 0 1) ∧ 0 ≤ interceptHull (rr k) c 0 ∧
      MonotoneOn (interceptHull (rr k) c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull (rr k) c q = interceptHull (rr k) c a * (1 - q) / (1 - a) := by
  have hβ0 : 0 < β := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have hr0 : rr k 0 = 0 := by rw [haff 0 ⟨le_rfl, hQ.1.le⟩, mul_zero]
  have hrQ : rr k Q = β * Q := haff Q ⟨hQ.1.le, le_rfl⟩
  set G : ℝ → ℝ := fun p => ∏ j ∈ Finset.univ.erase k, (1 - sellQuantile (rr j) p) with hGdef
  have hGmem : ∀ p, G p ∈ Icc (0 : ℝ) 1 := fun p => prod_erase_mem rr hc h0 k p
  have hGmono : ∀ {p p' : ℝ}, p ≤ p' → G p ≤ G p' := by
    intro p p' hpp
    refine Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (sellQuantile_mem (hc j) (h0 j) p).1.2)
      (fun j _ => ?_)
    have := sellQuantile_anti (h0 j) hpp
    linarith
  have hsplitβ := receipt_split rr hr hc h0 k β
  change _ = β * (1 - (1 - sellQuantile (rr k) β) * G β) at hsplitβ
  rw [hAPβ, hsell] at hsplitβ
  set Gβ := G β with hGβdef
  have hGβ1 : β * (1 - (1 - Q) * Gβ) = 1 := hsplitβ.symm
  have hGβpos : 0 < Gβ := by
    by_contra hle
    push Not at hle
    have hbQ : 0 ≤ β * (1 - Q) := by nlinarith [hQ.2]
    nlinarith [mul_le_mul_of_nonneg_left hle hbQ]
  -- the window above `β` and the admissible raises
  set K := Gβ * Q * β / 2 with hKdef
  have hK : 0 < K := by have := hQ.1; positivity
  set v₁ := β + K / 2 with hv₁def
  set u₀ := min (min (β / 2) (K / 2)) (min (β - rightSlope (rr k) Q) ((rr k a - rr k 0) / Q))
    with hu₀def
  have hu₀ : 0 < u₀ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (div_pos (by linarith) hQ.1))
  set good : ℝ → Prop := fun Δ => 0 < Δ ∧ Δ ≤ u₀ * Q with hgooddef
  have hgood : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), good Δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
      (mul_pos hu₀ hQ.1))] with Δ h1 h2
    exact ⟨h1, h2.le⟩
  have hu_le : ∀ {Δ}, good Δ → Δ / Q ≤ u₀ := fun hΔ => by
    rw [div_le_iff₀ hQ.1]; exact hΔ.2
  have hu1 : ∀ {Δ}, good Δ → Δ / Q ≤ β / 2 := fun hΔ =>
    (hu_le hΔ).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : ∀ {Δ}, good Δ → Δ / Q ≤ K / 2 := fun hΔ =>
    (hu_le hΔ).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : ∀ {Δ}, good Δ → Δ / Q ≤ β - rightSlope (rr k) Q := fun hΔ =>
    (hu_le hΔ).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu4 : ∀ {Δ}, good Δ → Δ / Q ≤ (rr k a - rr k 0) / Q := fun hΔ =>
    (hu_le hΔ).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΔQ : ∀ {Δ}, good Δ → Δ = Δ / Q * Q := fun _ => (div_mul_cancel₀ _ hQ.1.ne').symm
  have hint : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ supportIntercept (rr k) Q := fun hΔ => by
    simp only [supportIntercept]
    rw [hrQ, hr0, zero_add]
    have h3 := hu3 hΔ
    rw [hΔQ hΔ]
    nlinarith [hQ.1]
  have hca : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ rr k a := fun hΔ => by
    have h4 := mul_le_mul_of_nonneg_right (hu4 hΔ) hQ.1.le
    rw [div_mul_cancel₀ _ hQ.1.ne', div_mul_cancel₀ _ hQ.1.ne'] at h4
    linarith
  -- the raised curve lies below the line `Δ + (β - Δ/Q) q`
  have hline : ∀ {Δ}, good Δ → ∀ q ∈ Icc (0 : ℝ) 1,
      interceptHull (rr k) (rr k 0 + Δ) q ≤ Δ + (β - Δ / Q) * q := by
    intro Δ hΔ q hq
    have hmaj : (β - Δ / Q, Δ) ∈ interceptMajorants (rr k) (rr k 0 + Δ) := by
      refine ⟨by rw [hr0, zero_add], fun x hx => ?_⟩
      simp only
      rcases le_total x Q with hxQ | hxQ
      · rw [haff x ⟨hx.1, hxQ⟩]
        have : Δ / Q * x ≤ Δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hQ.1]
          nlinarith [hΔ.1, hx.1]
        nlinarith
      · have hs := le_support (hr k) hQ hx
        rw [hrQ] at hs
        have h3 := hu3 hΔ
        have : rightSlope (rr k) Q * (x - Q) ≤ (β - Δ / Q) * (x - Q) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hQQ : Δ / Q * Q = Δ := div_mul_cancel₀ _ hQ.1.ne'
        nlinarith
    have := interceptHull_le_line hq hmaj
    simpa only [add_comm] using this
  -- the selling probability of the raised buyer above `β`
  have hsupper : ∀ {Δ}, good Δ → ∀ p > β,
      sellQuantile (interceptHull (rr k) (rr k 0 + Δ)) p ≤ Δ / (p - β + Δ / Q) := by
    intro Δ hΔ p hp
    have hden : 0 < p - β + Δ / Q := by have := div_pos hΔ.1 hQ.1; linarith
    have hH0 : 0 ≤ interceptHull (rr k) (rr k 0 + Δ) 0 :=
      (h0 k).trans (le_interceptHull (hc k) ⟨le_rfl, zero_le_one⟩)
    refine csSup_le ⟨0, zero_mem_sellSet hH0 p⟩ fun q hq => ?_
    have h1 := hline hΔ q hq.1
    rw [le_div_iff₀ hden]
    nlinarith [hq.2]
  classical
  set R : ℝ → Fin N → ℝ → ℝ := fun Δ =>
    if good Δ then Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) else rr
  have hRgood : ∀ {Δ}, good Δ → R Δ = Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) :=
    fun hΔ => ite_eq_left hΔ
  have hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε := by
    intro i ε hε
    filter_upwards [hgood, nhdsWithin_le_nhds (gt_mem_nhds hε)] with Δ hΔ hΔε q hq
    rw [hRgood hΔ]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have h1 := le_interceptHull (c := rr i 0 + Δ) (hc i) hq
      have h2 := interceptHull_le_add (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin (c := rr i 0 + Δ)
        (by linarith [hΔ.1]) hq
      rw [abs_lt]; constructor <;> linarith
    · rw [Function.update_of_ne hik]; simpa using hε
  have hR0 : ∀ Δ i, 0 ≤ R Δ i 0 := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact (h0 i).trans (le_interceptHull (hc i) ⟨le_rfl, zero_le_one⟩)
      · rw [Function.update_of_ne hik]; exact h0 i
    · simp only [R, ite_eq_right hΔ]; exact h0 i
  have hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1) := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · rw [hik, Function.update_self]
        exact continuousOn_interceptHull (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hQ
          (by linarith [hΔ.1]) (hint hΔ)
      · rw [Function.update_of_ne hik]; exact hc i
    · simp only [R, ite_eq_right hΔ]; exact hc i
  have hRp : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i) ∧ ContinuousOn (R Δ i) (Icc 0 1) ∧
      0 ≤ R Δ i 0 := by
    intro Δ i
    refine ⟨?_, hRc Δ i, hR0 Δ i⟩
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · rw [hik, Function.update_self]; exact concaveOn_interceptHull (hc k)
      · rw [Function.update_of_ne hik]; exact hr i
    · simp only [R, ite_eq_right hΔ]; exact hr i
  have hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₁ →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1 := by
    filter_upwards [hgood] with Δ hΔ p hp hpv
    rw [hRgood hΔ]
    rcases le_or_gt p β with hpβ | hpβ
    · -- prices up to `β`: unchanged
      refine le_of_eq_of_le ?_ (hfeas p hp)
      rw [expectedAnonymousRevenue_eq, expectedAnonymousRevenue_eq]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        have hsellp : Q ≤ sellQuantile (rr i) p := by
          refine le_csSup (bddAbove_sellSet p) ⟨⟨hQ.1.le, hQ.2.le⟩, ?_⟩
          rw [hrQ]; exact mul_le_mul_of_nonneg_right hpβ hQ.1.le
        exact real_Iio_valueLaw_eq_of_eqOn_Icc (hr i) (hc i) (h0 i)
          (concaveOn_interceptHull (hc i))
          (continuousOn_interceptHull (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin hQ
            (by linarith [hΔ.1]) (hint hΔ))
          (fun q hq => le_interceptHull (hc i) hq)
          (fun q hq => interceptHull_eq_of_le_supportIntercept (hr i) (hc i) (h0 i) ha0 ha1 hmono
            hlin hQ (hint hΔ) hq) hsellp
      · rw [Function.update_of_ne hik]
    · -- prices in `(β, v₁]`
      set u := Δ / Q with hudef
      set t := p - β with htdef
      have ht : 0 < t := by simp only [htdef]; linarith
      have htK : t ≤ K / 2 := by simp only [htdef, hv₁def] at hpv ⊢; linarith
      have hu : 0 < u := div_pos hΔ.1 hQ.1
      have hΔu : Δ = u * Q := hΔQ hΔ
      have hprod : ∏ j ∈ Finset.univ.erase k,
          (1 - sellQuantile (Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) j) p) = G p :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hsplit : ∫ v, anonymousReceipt p v ∂Measure.pi
          (fun i => valueLaw (Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) i)) =
          p * (1 - (1 - sellQuantile (interceptHull (rr k) (rr k 0 + Δ)) p) * G p) := by
        have hs := receipt_split (R Δ) (fun i => (hRp Δ i).1) (fun i => (hRp Δ i).2.1)
          (fun i => (hRp Δ i).2.2) k p
        rw [hRgood hΔ] at hs
        rw [hs, Function.update_self, hprod]
      rw [hsplit]
      set s := sellQuantile (interceptHull (rr k) (rr k 0 + Δ)) p with hsdef
      have hsu : s ≤ Δ / (t + u) := by
        have h' := hsupper hΔ p hpβ
        rwa [show p - β + Δ / Q = t + u by rw [htdef, hudef]] at h'
      have hs1 : s ≤ 1 := by
        have hH0 : 0 ≤ interceptHull (rr k) (rr k 0 + Δ) 0 :=
          (h0 k).trans (le_interceptHull (hc k) ⟨le_rfl, zero_le_one⟩)
        exact csSup_le ⟨0, zero_mem_sellSet hH0 p⟩ fun _ hq => hq.1.2
      have hGp : Gβ ≤ G p := hGmono hpβ.le
      -- `AP_new(p) ≤ p (1 - (1 - Δ/(t+u)) Gβ) ≤ 1`
      have hstep1 : p * (1 - (1 - s) * G p) ≤ p * (1 - (1 - Δ / (t + u)) * Gβ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : (1 - Δ / (t + u)) * Gβ ≤ (1 - s) * G p :=
          calc (1 - Δ / (t + u)) * Gβ ≤ (1 - s) * Gβ :=
                mul_le_mul_of_nonneg_right (by linarith) hGβpos.le
            _ ≤ (1 - s) * G p := mul_le_mul_of_nonneg_left hGp (by linarith)
        linarith
      have hstep2 : p * (1 - (1 - Δ / (t + u)) * Gβ) ≤ 1 := by
        have htu : 0 < t + u := by linarith
        have htu0 : t + u ≠ 0 := htu.ne'
        have hpt : p = β + t := by simp only [htdef]; ring
        have hfrac : Δ / (t + u) = u * Q / (t + u) := by rw [hΔu]
        -- `p (1 - (1 - Δ/(t+u)) Gβ) - 1 = t [(1 - Gβ) - Gβ Q (β - u)/(t + u)]`
        have hkey : (1 - Gβ) * (t + u) ≤ Gβ * Q * (β - u) := by
          have hG1 : Gβ ≤ 1 := (hGmem β).2
          have hu2' : u ≤ K / 2 := hu2 hΔ
          have hu1' : u ≤ β / 2 := hu1 hΔ
          have h1 : (1 - Gβ) * (t + u) ≤ t + u := by
            nlinarith [hGβpos]
          have h2 : K ≤ Gβ * Q * (β - u) := by
            simp only [hKdef]
            have := mul_pos hGβpos hQ.1
            nlinarith
          linarith
        rw [hfrac, hpt]
        rw [show (β + t) * (1 - (1 - u * Q / (t + u)) * Gβ) =
            β * (1 - (1 - Q) * Gβ) + t * ((1 - Gβ) - Gβ * Q * (β - u) / (t + u)) by
          field_simp; ring, hGβ1]
        have : (1 - Gβ) - Gβ * Q * (β - u) / (t + u) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ htu]; exact hkey
        linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le this]
      exact hstep1.trans hstep2
  have hv₁ : 0 < v₁ := by simp only [hv₁def]; linarith
  have hev := eventually_integral_anonymousReceipt_le_one hr hc h0 htail hv₁
    (fun p hp => hstrict p (lt_of_lt_of_le (by simp only [hv₁def]; linarith) hp)) hR
    (fun Δ i => (hRp Δ i).1) hR0 hRc hloc
  obtain ⟨Δ, hΔ, hfΔ⟩ := (hgood.and hev).exists
  refine ⟨rr k 0 + Δ, by linarith [hΔ.1], fun p hp => ?_,
    interceptHull_shape (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hQ (by linarith [hΔ.1]) (hint hΔ)
      (hca hΔ)⟩
  have := hfΔ p hp
  rwa [hRgood hΔ] at this


/-- **Active sellers at the binding price have positive intercept.** Let base curves `r i` be
concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and
linear `(r i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`, `IsLexMax r a r₀ x`,
strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i = hullChop (r i) (a i)
(x i).1 (x i).2`), and a finite price `β > 1` where the independent-buyer expected anonymous
receipt under `chopLaws r a r₀ x` equals `1` at `β` and is `< 1` on `(β, ∞)`, every buyer `k`
selling at `β` (`(valueLaw g_k).real (Iio β) < 1`) satisfies `0 < g_k(0)`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 (Analysis I). -/
theorem pos_intercept_of_seller_of_isLexMax
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x)
    (htail : (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 < 1) {β : ℝ}
    (hβ : 1 < β)
    (hbind : ∫ v, anonymousReceipt β v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = 1)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v
      ∂Measure.pi (fun j => (chopLaws r a r₀ x j : Measure ℝ)) < 1) {k : Fin n}
    (hsell : (valueLaw (hullChop (r k) (a k) (x k).1 (x k).2)).real (Iio β) < 1) :
    0 < hullChop (r k) (a k) (x k).1 (x k).2 0 := by
  obtain ⟨hcap, m, -, hm, -⟩ := sellers_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax hβ hstrict
    htail hsell
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  obtain ⟨hgc, hgcont, hg0, hg0nn, hgmono, hglin⟩ := hsh k
  set g := hullChop (r k) (a k) (x k).1 (x k).2 with hgdef
  have hQ0 : 0 < sellQuantile g β := by
    rw [valueLaw_real_Iio hgc hgcont hg0nn] at hsell; linarith
  set Q := sellQuantile g β with hQdef
  have hg1 : g 1 = 0 := by rw [hglin 1 ⟨(ha k).2.le, le_rfl⟩]; ring
  have hknot : interceptHull (r k) (x k).1 (a k) = r k (a k) :=
    interceptHull_apply_knot (hc k) (fun q hq => le_apply_knot (h0 k) (ha k).1 (ha k).2 (hmono k)
      (hlin k) hq)
      ⟨(ha k).1.le, (ha k).2.le⟩ (hbox k).2.2.2
  have hga : g (a k) = r k (a k) - (x k).2 := by
    rw [hgdef, hullChop_apply_knot _ (ha k).2, hknot]
  have hra : g 0 < g (a k) := by rw [hg0, hga]; linarith
  by_contra hn
  have hz : g 0 = 0 := le_antisymm (le_of_not_gt hn) hg0nn
  have heq := mul_sellQuantile_eq_of_affine hgcont hg0nn hg1 (by linarith : 0 < β) hQ0 hm
  rw [hz, zero_add] at heq
  have hmβ : m = β := (mul_right_cancel₀ hQ0.ne' heq).symm
  have haff : ∀ q ∈ Icc 0 Q, g q = β * q := fun q hq => by rw [hm q hq, hz, zero_add, hmβ]
  have hmem := sellQuantile_mem hgcont hg0nn β
  have hQ1 : Q < 1 := by
    apply lt_of_le_of_ne hmem.1.2
    intro h
    have hb := hmem.2
    rw [h, mul_one, hg1] at hb
    linarith
  have hQi : Q ∈ Ioo (0 : ℝ) 1 := ⟨hQ0, hQ1⟩
  have hs := le_support hgc hQi (y := 0) ⟨le_rfl, zero_le_one⟩
  rw [hz, haff Q ⟨hQ0.le, le_rfl⟩, zero_sub, mul_neg] at hs
  have hsl : rightSlope g Q ≤ β := by
    by_contra! hh
    nlinarith only [hs, mul_pos (sub_pos.mpr hh) hQ0]
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  set gs : Fin n → ℝ → ℝ := fun i => hullChop (r i) (a i) (x i).1 (x i).2 with hgs
  set rr : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => b * (1 - q)) gs with hrr
  have hrrp : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j) ∧ ContinuousOn (rr j) (Icc 0 1) ∧
      0 ≤ rr j 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hrr, Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb⟩
    · simp only [hrr, Fin.cons_succ]; exact ⟨(hsh i).1, (hsh i).2.1, (hsh i).2.2.2.1⟩
  have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = fun j => valueLaw (rr j) := by
    funext j
    refine Fin.cases rfl (fun i => rfl) j
  have hsum : ∑ j, rr j 0 < 1 := by
    rw [Fin.sum_univ_succ]
    simp only [hrr, Fin.cons_zero, Fin.cons_succ, sub_zero, mul_one]
    exact htail
  have hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun j => valueLaw (rr j)) ≤ 1 :=
    fun p hp => by rw [← hlaw]; exact hmax.1.1.2 p hp
  rw [hlaw] at hbind hstrict
  rcases lt_or_eq_of_le hsl with hkink | hnokink
  · obtain ⟨c, hcg, hcfeas, -, hHcont, -⟩ := exists_interceptHull_feasible_of_atom (k := k.succ)
      (fun j => (hrrp j).1) (fun j => (hrrp j).2.1) (fun j => (hrrp j).2.2) (ha k).1 (ha k).2
      hgmono hglin hQi rfl haff hkink hra hβ hfeas hbind hstrict hsum
    obtain ⟨p, hp, hlt⟩ := exists_one_lt_integral_anonymousReceipt_of_raise_of_continuousOn hr hc
      h0 ha hmono hlin hr₀ hmax hcap (c := c) hcg hHcont
    have := hcfeas p hp
    rw [valueLaw_update_cons] at this
    exact absurd this (not_le.mpr hlt)
  · have hd := hasDerivWithinAt_rightSlope (hgc.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hQi
    rw [hnokink] at hd
    obtain ⟨p, hp1, -, hp⟩ := exists_one_lt_integral_anonymousReceipt_of_atom (rr := rr)
      (fun j => (hrrp j).1) (fun j => (hrrp j).2.1) (fun j => (hrrp j).2.2) (k := k.succ) hβ hQ0
      hQ1 rfl haff hd hbind
    linarith [hfeas p hp1]

end MathlibExt.GameTheory.MechanismDesign.JQCompact
