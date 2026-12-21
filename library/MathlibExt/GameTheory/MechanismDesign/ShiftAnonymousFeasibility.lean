/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ShiftStep
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
import MathlibExt.GameTheory.MechanismDesign.EqualRevenueAnonymousPricing

@[expose] public section

/-! # Anonymous-pricing feasibility after the shift step (Lemma 8, Analysis III)

Instance of Lemma 8 of Jin, Lu, Qi, Tang and Xiao: independent buyers `0, …, n`, buyer `0` a
special buyer and buyer `i + 1` the law `valueLaw (r i)` of a curve `r i` that is continuous and
concave on `[0, 1]`, with `r i 0 ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, r i aᵢ)` to
`(1, 0)`, `0 < aᵢ < 1` (the shape of Lemma 2; then `aᵢ` maximizes `r i` and `r i aᵢ / aᵢ` is its
monopoly price). The shifted instance has a special buyer of mass `1` and the curves
`shift (r i) aᵢ zᵢ` for cuts `0 ≤ zᵢ ≤ aᵢ` with `r₀ + ∑ᵢ r i zᵢ = 1` (`ShiftStep`). Receipts are
expected receipts of the common posted price, `∫ anonymousReceipt p ∂(Measure.pi …)`.

* `integral_anonymousReceipt_shift_le` (Case II, with Lemma 29): on a set `T ⊆ (1, ∞)` of prices
  at which every cut still sells (`p zᵢ ≤ r i zᵢ`) and which contains the monopoly price of every
  buyer cut strictly inside (`zᵢ < aᵢ`), if the special mass is `r₀ ≥ 1/2`, every monopoly price
  exceeds `1` (`aᵢ < r i aᵢ`) and the original instance earns at most `1` at every price of `T`, the
  shifted instance earns no more than the original at every price of `T`. The special buyers enter
  only through their left CDFs at the prices of `T`: `p / (p + r₀)` before and `p / (p + 1)`
  after, as for equal-revenue laws of masses `r₀` and `1`.
* `integral_anonymousReceipt_cons_eq_of_le_mul` (Case I): if every curve lies below `θ q` on
  `[0, 1]`, at every price `p > θ`, `p > 0` only the special buyer can buy, and the receipt is
  `p c / (p + c)` for a special left CDF `p / (p + c)`, `c > 0`. This is strictly below `c` at every
  such finite price; `c` is only the limit as `p → ∞`. With `c = 1` the shifted instance is
  feasible above `θ`.

Both are statements at each price, with receipts from the closed form
`integral_anonymousReceipt_cons_valueLaw`; the choice of the cuts `zᵢ` and of `θ` in Algorithm 4,
and the claim that every price is covered by one of the two cases, are not formalized here. `T`
may be empty, and nothing asserts the existence of a maximizing price. Case I needs `p > θ`
strictly: at `p = θ` a curve touching `θ q` still sells with ties accepted (see the tests).

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 8, Analysis III (Cases I and II) and Lemma 29
(Appendix C.3).
-/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- At the cutoff price `r(a)/a` of a curve continuous on `[0, 1]` with `r(0) ≥ 0`, linear from
`(a, r a)` to `(1, 0)` with `0 < a < 1` and `a < r a`, the selling quantile is `a`. -/
private lemma sellQuantile_peak {r : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1)
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) (hv : a < r a) :
    sellQuantile r (r a / a) = a := by
  have hR : 0 < r a := by linarith
  rw [sellQuantile_of_linearTail hc h0 ha0 ha1 hlin hR (div_pos hR ha0) le_rfl]
  have e : (1 - a) * (r a / a) + r a = r a / a := by field_simp; ring
  rw [e, div_div_eq_mul_div]
  field_simp

private lemma prod_ite_succ {M : Type*} [CommMonoid M] {n : ℕ} (k : ℕ) (hk : k < n)
    (f g : Fin n → M) :
    (∏ i : Fin n, if i.val < k + 1 then g i else f i) =
      g ⟨k, hk⟩ * ∏ i ∈ Finset.univ.erase ⟨k, hk⟩, if i.val < k then g i else f i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
  simp only [lt_add_one, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i.val ≠ k := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
  have : i.val < k + 1 ↔ i.val < k := by omega
  simp only [this]

private lemma prod_ite_self {M : Type*} [CommMonoid M] {n : ℕ} (k : ℕ) (hk : k < n)
    (f g : Fin n → M) :
    (∏ i : Fin n, if i.val < k then g i else f i) =
      f ⟨k, hk⟩ * ∏ i ∈ Finset.univ.erase ⟨k, hk⟩, if i.val < k then g i else f i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)]
  simp

private lemma sum_ite_succ {n : ℕ} (k : ℕ) (hk : k < n) (c : Fin n → ℝ) :
    (∑ i : Fin n, if i.val < k + 1 then c i else 0) =
      c ⟨k, hk⟩ + ∑ i : Fin n, if i.val < k then c i else 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n => if i.val < k + 1 then c i else 0)
      (Finset.mem_univ ⟨k, hk⟩),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin n => if i.val < k then c i else 0)
      (Finset.mem_univ ⟨k, hk⟩)]
  simp only [lt_add_one, ↓reduceIte, lt_irrefl, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i.val ≠ k := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
  have : i.val < k + 1 ↔ i.val < k := by omega
  simp only [this]

/-- **Anonymous-price receipts after shifting the quantile cuts.** Let `n + 1` independent
buyers have probability laws: a special buyer `μ₀` and buyers `i + 1` with `valueLaw (r i)`,
where each `r i` is continuous and concave on `[0, 1]`, `r i 0 ≥ 0`, nondecreasing on `[0, aᵢ]`,
linear from `(aᵢ, r i aᵢ)` to `(1, 0)` with `0 < aᵢ < 1`, and `aᵢ < r i aᵢ` (monopoly price `r i
aᵢ / aᵢ > 1`). Let the cuts satisfy `0 ≤ zᵢ ≤ aᵢ` and `r₀ + ∑ᵢ r i zᵢ = 1` with `r₀ ≥ 1/2`. Let
`T ⊆ (1, ∞)` be a set of prices such that every cut sells at every `p ∈ T` (`p zᵢ ≤ r i zᵢ`) and
`T` contains the monopoly price `r i aᵢ / aᵢ` of every buyer with `zᵢ < aᵢ`. For the old and new
special probability laws assume the left CDFs `μ₀((-∞, p)) = p / (p + r₀)` and `ν₀((-∞, p)) = p
/ (p + 1)` at the prices `p ∈ T` only. If the original instance earns at most `1` at every price
of `T`, then at every `p ∈ T` the instance with `ν₀` and the shifted curves `shift (r i) aᵢ zᵢ`
earns at most what the original earns at `p`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, Lemma 8, Analysis III, Case II, and Lemma 29 (Appendix C.3). The source
proves this for `T = (1, θ]` with the cuts and `θ` of its Algorithm 4; the statement for a
general price set `T` is derived here. -/
theorem integral_anonymousReceipt_shift_le {n : ℕ} (μ₀ ν₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν₀] {r : Fin n → ℝ → ℝ} {a z : Fin n → ℝ} {r₀ : ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hv : ∀ i, a i < r i (a i)) (hz0 : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a i)
    (hr₀ : 1 / 2 ≤ r₀) (hsum : r₀ + ∑ i, r i (z i) = 1) {T : Set ℝ} (hT : T ⊆ Ioi 1)
    (hF₀ : ∀ p ∈ T, μ₀.real (Iio p) = p / (p + r₀))
    (hG₀ : ∀ p ∈ T, ν₀.real (Iio p) = p / (p + 1))
    (hsell : ∀ p ∈ T, ∀ i, p * z i ≤ r i (z i))
    (hpeak : ∀ i, z i < a i → r i (a i) / a i ∈ T)
    (hfeas : ∀ p ∈ T, ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) ≤ 1)
    {p : ℝ} (hp : p ∈ T) :
    ∫ v, anonymousReceipt p v ∂Measure.pi
        (Fin.cons ν₀ fun i => valueLaw (shift (r i) (a i) (z i)) : Fin (n + 1) → Measure ℝ) ≤
      ∫ v, anonymousReceipt p v ∂Measure.pi
        (Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) := by
  have hr₀0 : 0 ≤ r₀ := by linarith
  have hrz : ∀ i, 0 ≤ r i (z i) := fun i =>
    le_trans (h0 i) ((hmono i) ⟨le_rfl, (hz0 i).trans (hza i)⟩
      ⟨hz0 i, hza i⟩ (hz0 i))
  set F : Fin n → ℝ → ℝ := fun i q => 1 - sellQuantile (r i) q
  set G : Fin n → ℝ → ℝ := fun i q => 1 - sellQuantile (shift (r i) (a i) (z i)) q
  have hF : ∀ i q, F i q ∈ Icc (0 : ℝ) 1 := by
    intro i q
    have := (sellQuantile_mem (hc i) (h0 i) q).1
    exact ⟨by simp only [F]; linarith [this.2], by simp only [F]; linarith [this.1]⟩
  have hG : ∀ i q, G i q ∈ Icc (0 : ℝ) 1 := by
    intro i q
    have := (sellQuantile_mem (continuousOn_shift (hc i) (ha1 i) (hz0 i) (hza i))
      (by rw [shift_zero (hr i) (ha1 i) (hz0 i) (hza i) (hmono i)]) q).1
    exact ⟨by simp only [G]; linarith [this.2], by simp only [G]; linarith [this.1]⟩
  set S : ℕ → ℝ := fun k => r₀ + ∑ i : Fin n, if i.val < k then r i (z i) else 0
  set P : ℕ → ℝ → ℝ := fun k q =>
    q / (q + S k) * ∏ i : Fin n, if i.val < k then G i q else F i q
  have hS0 : ∀ k, r₀ ≤ S k := fun k => by
    simp only [S]
    have : 0 ≤ ∑ i : Fin n, if i.val < k then r i (z i) else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs; exacts [hrz i, le_rfl]
    linarith
  have hrest : ∀ k q, ∀ s : Finset (Fin n),
      0 ≤ ∏ i ∈ s, (if i.val < k then G i q else F i q) ∧
        ∏ i ∈ s, (if i.val < k then G i q else F i q) ≤ 1 := by
    intro k q s
    refine ⟨Finset.prod_nonneg fun i _ => ?_, Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => ?_⟩
    all_goals split_ifs
    all_goals first | exact (hG i q).1 | exact (hF i q).1 | exact (hG i q).2 | exact (hF i q).2
  -- one swap
  have hstep : ∀ k (hk : k < n), ∀ q > 0,
      r (⟨k, hk⟩ : Fin n) (a ⟨k, hk⟩) - S k - r ⟨k, hk⟩ (z ⟨k, hk⟩) ≤ q * (a ⟨k, hk⟩ - z ⟨k, hk⟩) →
      q * z ⟨k, hk⟩ ≤ r ⟨k, hk⟩ (z ⟨k, hk⟩) → P k q ≤ P (k + 1) q := by
    intro k hk q hq hline hz
    set i₀ : Fin n := ⟨k, hk⟩
    have key := shift_feasible (hr i₀) (hc i₀) (h0 i₀) (ha0 i₀) (ha1 i₀) (hmono i₀) (hlin i₀)
      (hz0 i₀) (hza i₀) (le_trans hr₀0 (hS0 k)) hq hz hline
    have hSk1 : S (k + 1) = S k + r i₀ (z i₀) := by
      simp only [S]; rw [sum_ite_succ k hk]; ring
    simp only [P]
    rw [prod_ite_succ k hk, prod_ite_self k hk, hSk1, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right key (hrest k q _).1
  -- the chain
  have hchain : ∀ k ≤ n, ∀ q ∈ T, P 0 q ≤ P k q := by
    intro k
    induction k with
    | zero => intro _ q _; exact le_rfl
    | succ k ih =>
      intro hk q hq
      have hkn : k < n := by omega
      set i₀ : Fin n := ⟨k, hkn⟩
      have hq1 : 1 < q := hT hq
      refine (ih hkn.le q hq).trans (hstep k hkn q (by linarith) ?_ (hsell q hq i₀))
      rcases eq_or_lt_of_le (hza i₀) with heq | hlt
      · have := hS0 k
        rw [heq]; linarith
      · -- Lemma 29 at the monopoly price
        set v := r i₀ (a i₀) / a i₀
        have hvT := hpeak i₀ hlt
        have hv1 : 1 < v := hT hvT
        have hv0 : 0 < v := by linarith
        have hold := hfeas v hvT
        rw [integral_anonymousReceipt_cons_valueLaw μ₀ r hr hc h0, hF₀ v hvT] at hold
        have hP0 : P 0 v = v / (v + r₀) * ∏ i, (1 - sellQuantile (r i) v) := by
          simp [P, S, F]
        have hIH := ih hkn.le v hvT
        have hPk : P k v ≤ v / (v + S k) * (1 - a i₀) := by
          simp only [P]
          rw [prod_ite_self k hkn]
          have hFv : F i₀ v = 1 - a i₀ := by
            simp only [F]
            rw [sellQuantile_peak (hc i₀) (h0 i₀) (ha0 i₀) (ha1 i₀) (hlin i₀) (hv i₀)]
          rw [hFv]
          have hfac : 0 ≤ v / (v + S k) := div_nonneg hv0.le (by linarith [hS0 k])
          have h1a : 0 ≤ 1 - a i₀ := by linarith [ha1 i₀]
          have := (hrest k v (Finset.univ.erase i₀)).2
          nlinarith [mul_nonneg hfac h1a]
        have hfeas29 : v * (1 - v / (v + S k) * (1 - a i₀)) ≤ 1 := by
          rw [← hP0] at hold
          nlinarith
        have h29 := lemma29 (ha0 i₀) (ha1 i₀) (hv i₀) (by linarith [hS0 k]) hfeas29
        have hz := hsell q hq i₀
        nlinarith [ha0 i₀]
  have hn := hchain n le_rfl p hp
  have hp1 : 1 < p := hT hp
  have hp0 : 0 < p := by linarith
  rw [integral_anonymousReceipt_cons_valueLaw μ₀ r hr hc h0, hF₀ p hp]
  have hnew : ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons ν₀ fun i => valueLaw (shift (r i) (a i) (z i)) : Fin (n + 1) → Measure ℝ) =
        p * (1 - P n p) := by
    rw [integral_anonymousReceipt_cons_valueLaw ν₀ (fun i => shift (r i) (a i) (z i))
      (fun i => concaveOn_shift (hr i) (ha1 i) (hz0 i) (hza i)
        (hmono i))
      (fun i => continuousOn_shift (hc i) (ha1 i) (hz0 i) (hza i))
      (fun i => (shift_zero (hr i) (ha1 i) (hz0 i) (hza i)
        (hmono i)).ge), hG₀ p hp]
    have hSn : S n = 1 := by
      simp only [S]
      rw [← hsum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    simp only [P, hSn]
    congr 3
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceIte, G]
  rw [hnew]
  have hP0 : P 0 p = p / (p + r₀) * ∏ i, (1 - sellQuantile (r i) p) := by
    simp [P, S, F]
  rw [← hP0]
  nlinarith

/-- **The receipt strictly above the ordinary buyers’ price bound.** Take a special buyer with
probability law `ν₀`, independent of the `n` buyers with laws `valueLaw (s i)`. Suppose its left
CDF at this price `p` is `p / (p + c)`, with `c > 0`, and each `s i` is continuous and concave
on `[0, 1]` with `s i 0 ≥ 0` and `s i q ≤ θ q` on `[0, 1]`. If `θ < p` and `0 < p`, then the
expected receipt of `p` is `p c / (p + c)`, which is strictly less than `c`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, Lemma 8, Analysis III, Case I (Appendix C.3), with `c = 1`. -/
theorem integral_anonymousReceipt_cons_eq_of_le_mul {n : ℕ} (ν₀ : Measure ℝ)
    [IsProbabilityMeasure ν₀] {s : Fin n → ℝ → ℝ} (hs : ∀ i, ConcaveOn ℝ (Icc 0 1) (s i))
    (hsc : ∀ i, ContinuousOn (s i) (Icc 0 1)) (hs0 : ∀ i, 0 ≤ s i 0) {θ c p : ℝ} (hc : 0 < c)
    (hbelow : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, s i q ≤ θ * q) (hp : θ < p) (hp0 : 0 < p)
    (hG₀ : ν₀.real (Iio p) = p / (p + c)) :
    ∫ v, anonymousReceipt p v ∂Measure.pi
        (Fin.cons ν₀ fun i => valueLaw (s i) : Fin (n + 1) → Measure ℝ) = p * c / (p + c) ∧
      p * c / (p + c) < c := by
  have hzero : ∀ i, sellQuantile (s i) p = 0 := by
    intro i
    have : sellSet (s i) p = {0} := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hq, h⟩
        have := hbelow i q hq
        by_contra hne
        have hq0 : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
        nlinarith
      · rintro rfl
        exact ⟨⟨le_rfl, zero_le_one⟩, by simpa using hs0 i⟩
    rw [sellQuantile, this, csSup_singleton]
  have hpc : 0 < p + c := by linarith
  refine ⟨?_, ?_⟩
  · rw [integral_anonymousReceipt_cons_valueLaw ν₀ s hs hsc hs0, hG₀]
    simp only [hzero, sub_zero, Finset.prod_const_one, mul_one]
    field_simp
    ring
  · rw [div_lt_iff₀ hpc]
    nlinarith

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
