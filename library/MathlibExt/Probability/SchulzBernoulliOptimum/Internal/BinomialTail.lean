/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.NumberTheory.StrictStirlingCorrection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The binomial tail as a function of the success probability

For `n` independent trials with success probability `0 ≤ p ≤ 1`, the lower tail
`1 - binomTail n (k + 1) p` is the probability of at most `k` successes. For `0 < k < n` we bound
this tail at `k / n`, estimate its decrease immediately to the right of `k / n` and compare it with
the normal approximation for `0 < p < k / n`. These estimates are used for the Berry–Esseen constant
of two-point laws.
-/

open Real Set ProbabilityTheory Filter Topology MetaMathlibExt

@[expose] public section

namespace BerryEsseenWanted.SchulzBernoulliOptimum.Internal

/-! ### Derivatives in the success probability -/

/-- The binomial mass polynomial at `k` for `n` trials; for `0 ≤ u ≤ 1`, the probability of exactly
`k` successes with success probability `u`. -/
noncomputable def bmass (n k : ℕ) (u : ℝ) : ℝ :=
  (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k)

/-- The binomial mass at `k ≤ n` is positive for `0 < u < 1`. -/
lemma bmass_pos {n k : ℕ} (hk : k ≤ n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < bmass n k u :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hu.1 _))
    (pow_pos (sub_pos.mpr hu.2) _)

/-- The binomial mass is nonnegative for `0 ≤ u ≤ 1`. -/
lemma bmass_nonneg {n k : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ bmass n k u :=
  ProbabilityTheory.binomial_nonneg (n := n) (k := k) (p := ⟨u, hu⟩)

private lemma continuous_bmass (n k : ℕ) : Continuous (bmass n k) := by unfold bmass; fun_prop

/-- The derivative of the binomial mass in the success probability, for `k ≤ n` and `0 < u < 1`. -/
lemma hasDerivAt_bmass {n k : ℕ} (hk : k ≤ n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (bmass n k) (bmass n k u * ((k - n * u) / (u * (1 - u)))) u := by
  have hq : 0 < 1 - u := sub_pos.mpr hu.2
  have e (j : ℕ) {x : ℝ} (hx : 0 < x) : (j : ℝ) * x ^ (j - 1) = x ^ j * (j / x) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [← pow_sub_one_mul hj.ne' x]
      field_simp
  refine ((((hasDerivAt_id u).pow k).const_mul (n.choose k : ℝ)).mul
    (((hasDerivAt_id u).const_sub 1).pow (n - k))).congr_deriv ?_
  simp only [id, Pi.pow_apply, bmass]
  rw [e k hu.1, e (n - k) hq, Nat.cast_sub hk]
  have hu0 := hu.1.ne'
  field_simp
  ring

/-- For `k < n` and `u < 1`, the derivative of the upper binomial tail at cutoff `k + 1` in terms of
the mass. -/
lemma hasDerivAt_tail {n k : ℕ} (hk : k < n) {u : ℝ} (hu : u < 1) :
    HasDerivAt (binomTail n (k + 1)) ((n - k) * bmass n k u / (1 - u)) u := by
  convert hasDerivAt_binomTail (n := n) (k := k + 1) (by omega) (by omega) u using 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
      ((m + 1 : ℕ) - k : ℝ) * ((m + 1).choose k : ℝ) := by
    have h := Nat.choose_mul_succ_eq m k
    have hcast : ((m + 1 - k : ℕ) : ℝ) = (m + 1 : ℕ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [← hcast]
    have h' : (m.choose k : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((m + 1).choose k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  have hp : (1 - u) ^ (m + 1 - k) = (1 - u) ^ (m + 1 - (k + 1)) * (1 - u) := by
    rw [← pow_succ]; congr 1; omega
  have h1 : (1 - u) ≠ 0 := (sub_pos.mpr hu).ne'
  simp only [Nat.add_sub_cancel, bmass]
  rw [hp, hc]
  field_simp

/-! ### The tail at `k / n` -/

/-- Derivative of the left comparison function for `0 < k < n`, `κ = k / n` and `0 < t < κ`. -/
private lemma hasDerivAt_left {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    {t : ℝ}
    (ht : t ∈ Ioo 0 κ) :
    HasDerivAt (fun t ↦ binomTail n (k + 1) (κ - t) - (1 - κ) * ((κ / t - 1) * bmass n k (κ - t)))
      (κ * (1 - κ) * bmass n k (κ - t) / t ^ 2) t := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hu : κ - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h₁ := (hasDerivAt_tail hkn hu.2).comp t ((hasDerivAt_id t).const_sub κ)
  have h₂ := (hasDerivAt_bmass hkn.le hu).comp t ((hasDerivAt_id t).const_sub κ)
  have h₃ := (((hasDerivAt_inv ht.1.ne').const_mul κ).sub_const 1)
  refine (h₁.sub ((h₃.mul h₂).const_mul (1 - κ))).congr_deriv ?_
  simp only [Function.comp_apply, hk']
  have a₁ := ht.1.ne'
  have a₂ := hu.1.ne'
  have a₃ : 1 - (κ - t) ≠ 0 := (sub_pos.mpr hu.2).ne'
  field_simp
  ring

/-- Derivative of the right comparison function for `0 < k < n`, `κ = k / n` and `0 < s < 1 - κ`. -/
private lemma hasDerivAt_right {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (e : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (1 - κ)) :
    HasDerivAt (fun s ↦ binomTail n (k + 1) (κ + s) + (1 - κ) * ((κ / s + 1) * bmass n k (κ + s)) -
        2 * κ * (1 - κ) * e / (n + 2) * ((κ + s) * (1 - κ - s) * bmass n k (κ + s)))
      (-(κ * (1 - κ) * bmass n k (κ + s) / s ^ 2) * (1 - 2 * e * s ^ 3) -
        2 * κ * (1 - κ) * e * (1 - 2 * κ) / (n + 2) * bmass n k (κ + s)) s := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hu : κ + s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₁ := (hasDerivAt_tail hkn hu.2).comp s ((hasDerivAt_id s).const_add κ)
  have h₂ := (hasDerivAt_bmass hkn.le hu).comp s ((hasDerivAt_id s).const_add κ)
  have h₃ := (((hasDerivAt_inv hs.1.ne').const_mul κ).add_const 1)
  have h₄ := ((hasDerivAt_id s).const_add κ).mul ((hasDerivAt_id s).const_sub (1 - κ))
  refine ((h₁.add ((h₃.mul h₂).const_mul (1 - κ))).sub
    ((h₄.mul h₂).const_mul (2 * κ * (1 - κ) * e / (n + 2)))).congr_deriv ?_
  simp only [Function.comp_apply, id, hk', Pi.mul_apply]
  have a₁ := hs.1.ne'
  have a₂ := hu.1.ne'
  have a₃ : 1 - (κ + s) ≠ 0 := (sub_pos.mpr hu.2).ne'
  have a₄ : 1 - κ - s ≠ 0 := by rw [sub_sub]; exact a₃
  have a₅ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma reflect_aux {κ r m w : ℝ} (hm : 0 < m) (h₁ : 0 < κ * m - r)
    (h₂ : 0 < (1 - κ) * m + r) :
    r / m * (w / m ^ 2) / ((κ - r / m) * (1 - κ + r / m)) =
      r * w / (m * (κ * m - r) * ((1 - κ) * m + r)) := by
  have e₁ : κ - r / m = (κ * m - r) / m := by field_simp
  have e₂ : 1 - κ + r / m = ((1 - κ) * m + r) / m := by field_simp
  rw [e₁, e₂]
  field_simp

/-- The derivative of the reflecting map `s ↦ s / (1 + c s + e s³)` when `1 + c s + e s³ > 0`. -/
private lemma hasDerivAt_reflect {c e s : ℝ} (hMs : 0 < 1 + c * s + e * s ^ 3) :
    HasDerivAt (fun s ↦ s / (1 + c * s + e * s ^ 3))
      ((1 - 2 * e * s ^ 3) / (1 + c * s + e * s ^ 3) ^ 2) s := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + c * s + e * s ^ 3) (c + e * (3 * s ^ 2)) s := by
    refine ((((hasDerivAt_id s).const_mul c).const_add 1).add
      ((hasDerivAt_pow 3 s).const_mul e)).congr_deriv ?_
    norm_num
  refine ((hasDerivAt_id s).div hd hMs.ne').congr_deriv ?_
  simp only [id]
  ring

/-- For `0 < k < n`, `κ = k / n` and `0 < s < 1 - κ`, under the stated positivity and polynomial
hypotheses, the mass at the reflected point is at most the mass at `κ + s`. -/
private lemma reflect_mass_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ c e s : ℝ}
    (hκ : κ = (k : ℝ) / n)
    (hs : 0 < s) (hs1 : s < 1 - κ)
    (hM : ∀ r ∈ Icc 0 s, 0 < 1 + c * r + e * r ^ 3)
    (hMκ : ∀ r ∈ Icc 0 s, 0 < κ * (1 + c * r + e * r ^ 3) - r)
    (hpoly : ∀ r ∈ Ioo 0 (1 - κ), (1 + c * r + e * r ^ 3) * (κ * (1 + c * r + e * r ^ 3) - r) *
      ((1 - κ) * (1 + c * r + e * r ^ 3) + r) ≤ (1 - 2 * e * r ^ 3) * ((κ + r) * (1 - κ - r))) :
    bmass n k (κ - s / (1 + c * s + e * s ^ 3)) ≤ bmass n k (κ + s) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun s ↦ s / (1 + c * s + e * s ^ 3) := ⟨_, rfl⟩
  have hts (r : ℝ) (hr : r ∈ Icc 0 s) : t r ∈ Ico 0 κ := by
    rw [ht]
    refine ⟨div_nonneg hr.1 (hM r hr).le, ?_⟩
    rw [div_lt_iff₀ (hM r hr)]
    linarith [hMκ r hr]
  have hup (r : ℝ) (hr : r ∈ Icc 0 s) : κ + r ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hum (r : ℝ) (hr : r ∈ Icc 0 s) : κ - t r ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(hts r hr).2], by linarith [(hts r hr).1]⟩
  let L := fun r ↦ log (bmass n k (κ + r)) - log (bmass n k (κ - t r))
  have dL (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivAt L
      (n * (t r * ((1 - 2 * e * r ^ 3) / (1 + c * r + e * r ^ 3) ^ 2) /
        ((κ - t r) * (1 - κ + t r)) - r / ((κ + r) * (1 - κ - r)))) r := by
    have h₁ := ((hasDerivAt_bmass hkn.le (hup r hr)).comp r
      ((hasDerivAt_id r).const_add κ)).log (bmass_pos hkn.le (hup r hr)).ne'
    have dt := hasDerivAt_reflect (hM r hr)
    rw [← ht] at dt
    have h₂ := (HasDerivAt.comp (h₂ := bmass n k) (h := fun r ↦ κ - t r) r
      (hasDerivAt_bmass hkn.le (hum r hr)) (dt.const_sub κ)).log
      (bmass_pos hkn.le (hum r hr)).ne'
    refine (h₁.sub h₂).congr_deriv ?_
    simp only [Function.comp_apply]
    have b₁ := (bmass_pos hkn.le (hup r hr)).ne'
    have b₂ := (bmass_pos hkn.le (hum r hr)).ne'
    have b₃ := (hup r hr).1.ne'
    have b₅ := (hum r hr).1.ne'
    have b₇ : 1 - κ - r ≠ 0 := by rw [sub_sub]; exact (sub_pos.mpr (hup r hr).2).ne'
    have b₈ : 1 - κ + t r ≠ 0 := ne_of_gt (by linarith [(hts r hr).1])
    generalize t r = w at b₂ b₅ b₈ ⊢
    generalize (1 - 2 * e * r ^ 3) / (1 + c * r + e * r ^ 3) ^ 2 = z
    rw [hk', show 1 - (κ + r) = 1 - κ - r by ring, show 1 - (κ - w) = 1 - κ + w by ring]
    field_simp
    ring
  have hL : L 0 ≤ L s := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun r hr ↦ (dL r hr).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le
    · intro r hr
      rw [interior_Icc] at hr
      exact (dL r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr' := Ioo_subset_Icc_self hr
      rw [(dL r hr').deriv]
      apply mul_nonneg hn.le
      have hMr := hM r hr'
      have h₁ := hMκ r hr'
      have h₂ : 0 < (1 - κ) * (1 + c * r + e * r ^ 3) + r :=
        add_pos (mul_pos (by linarith) hMr) hr.1
      have h₃ : 0 < (κ + r) * (1 - κ - r) :=
        mul_pos (hup r hr').1 (by linarith [(hup r hr').2])
      rw [show t r = r / (1 + c * r + e * r ^ 3) by rw [ht], reflect_aux hMr h₁ h₂, sub_nonneg,
        div_le_div_iff₀ h₃ (mul_pos (mul_pos hMr h₁) h₂), mul_assoc r]
      exact mul_le_mul_of_nonneg_left (hpoly r ⟨hr.1, hr.2.trans hs1⟩) hr.1.le
  have h0 : L 0 = 0 := by simp [L, ht]
  rw [h0] at hL
  have hs' := right_mem_Icc.mpr hs.le
  have := (log_le_log_iff (bmass_pos hkn.le (hum s hs')) (bmass_pos hkn.le (hup s hs'))).mp
    (sub_nonneg.mp hL)
  rwa [ht] at this

/-- Let `0 < κ < 1` and `M(s) = 1 + c s + e s³`. If `M(s) > 0` and `2 e s³ < 1` on `[0, 1 - κ]` and
`κ M(1 - κ) ≤ 1 - κ`, some `s₁ ∈ (0, 1 - κ]` satisfies `s₁ / M(s₁) = κ` and `κ M(r) > r` for
`0 ≤ r < s₁`. -/
private lemma reflect_root {κ c e : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hM : ∀ s ∈ Icc 0 (1 - κ), 0 < 1 + c * s + e * s ^ 3)
    (h2 : ∀ s ∈ Icc 0 (1 - κ), 2 * e * s ^ 3 < 1)
    (hend : κ * (1 + c * (1 - κ) + e * (1 - κ) ^ 3) ≤ 1 - κ) :
    ∃ s₁ ∈ Ioc 0 (1 - κ), s₁ / (1 + c * s₁ + e * s₁ ^ 3) = κ ∧
      ∀ r ∈ Ico 0 s₁, 0 < κ * (1 + c * r + e * r ^ 3) - r := by
  obtain ⟨s₁, hs₁, hroot⟩ : ∃ s₁ ∈ Icc 0 (1 - κ), κ * (1 + c * s₁ + e * s₁ ^ 3) - s₁ = 0 := by
    have hc : ContinuousOn (fun s ↦ κ * (1 + c * s + e * s ^ 3) - s) (Icc 0 (1 - κ)) := by fun_prop
    have h := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ 1 - κ) hc
    obtain ⟨s, hs, h0⟩ := h (show (0 : ℝ) ∈ _ from ⟨by simpa using hend, by simp [hκ0.le]⟩)
    exact ⟨s, hs, h0⟩
  have hs₁0 : 0 < s₁ := by
    rcases hs₁.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hroot
      norm_num at hroot
      linarith
  have ht1 : s₁ / (1 + c * s₁ + e * s₁ ^ 3) = κ := by
    rw [div_eq_iff (hM s₁ hs₁).ne']
    linarith
  have tmono : StrictMonoOn (fun s ↦ s / (1 + c * s + e * s ^ 3)) (Icc 0 (1 - κ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs ↦ (hasDerivAt_reflect (hM s hs)).continuousAt.continuousWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    rw [(hasDerivAt_reflect (hM s hs')).deriv]
    exact div_pos (by linarith [h2 s hs']) (pow_pos (hM s hs') 2)
  refine ⟨s₁, ⟨hs₁0, hs₁.2⟩, ht1, fun r hr ↦ ?_⟩
  have hr' : r ∈ Icc 0 (1 - κ) := ⟨hr.1, hr.2.le.trans hs₁.2⟩
  have h := tmono hr' hs₁ hr.2
  simp only [ht1] at h
  rw [div_lt_iff₀ (hM r hr')] at h
  linarith

/-- For `0 < k < n` and `κ = k / n`, the limit of the sum of the two comparison terms as
`s → 0⁺`. -/
private lemma reflect_limit {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (c e w : ℝ)
    (hκ : κ = (k : ℝ) / n) :
    Tendsto (fun s ↦ (binomTail n (k + 1) (κ + s) + (1 - κ) * ((κ / s + 1) * bmass n k (κ + s)) -
        w * ((κ + s) * (1 - κ - s) * bmass n k (κ + s))) +
      (binomTail n (k + 1) (κ - s / (1 + c * s + e * s ^ 3)) -
        (1 - κ) * ((κ / (s / (1 + c * s + e * s ^ 3)) - 1) *
          bmass n k (κ - s / (1 + c * s + e * s ^ 3)))))
      (𝓝[>] 0) (𝓝 (2 * binomTail n (k + 1) κ + (1 - κ) * bmass n k κ * (2 - κ * c) -
        w * (κ * (1 - κ) * bmass n k κ))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hbc := continuous_bmass n k
  have hHc := continuous_binomTail n (k + 1)
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun s ↦ s / (1 + c * s + e * s ^ 3) := ⟨_, rfl⟩
  have hMc : Continuous fun s : ℝ ↦ 1 + c * s + e * s ^ 3 := by fun_prop
  have hMev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 1 + c * s + e * s ^ 3 :=
    nhdsWithin_le_nhds ((hMc.continuousAt (x := 0)).eventually (lt_mem_nhds (by norm_num)))
  have tid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have tt : Tendsto t (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (tid.div ((hMc.tendsto 0).mono_left nhdsWithin_le_nhds) (by norm_num))
      rw [ht]
      norm_num at h
      exact h
    · filter_upwards [hMev, self_mem_nhdsWithin] with s hs hs0
      rw [ht]
      exact div_pos hs0 hs
  have hd : HasDerivAt (bmass n k) 0 κ := by
    refine (hasDerivAt_bmass hkn.le ⟨hκ0, hκ1⟩).congr_deriv ?_
    rw [hk']
    simp
  have s₁ : Tendsto (fun s ↦ s⁻¹ * (bmass n k (κ + s) - bmass n k κ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hd.tendsto_slope_zero_right
  have hd' : HasDerivAt (fun u ↦ bmass n k (κ - u)) 0 0 := by
    have h := HasDerivAt.comp (h₂ := bmass n k) (h := fun u ↦ κ - u) (0 : ℝ)
      (by simpa using hd) ((hasDerivAt_id (0 : ℝ)).const_sub κ)
    exact h.congr_deriv (by simp)
  have s₂ : Tendsto (fun s ↦ (t s)⁻¹ * (bmass n k (κ - t s) - bmass n k κ)) (𝓝[>] 0) (𝓝 0) := by
    have h := hd'.tendsto_slope_zero_right
    simp only [zero_add, sub_zero, smul_eq_mul] at h
    exact h.comp tt
  have tt' := tt.mono_right (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have l₁ : Tendsto (fun s ↦ binomTail n (k + 1) (κ + s)) (𝓝[>] 0) (𝓝 (binomTail n (k + 1) κ)) := by
    have h := (hHc.tendsto _).comp (tid.const_add κ)
    rwa [add_zero] at h
  have l₂ : Tendsto (fun s ↦ binomTail n (k + 1) (κ - t s)) (𝓝[>] 0)
      (𝓝 (binomTail n (k + 1) κ)) := by
    have h := (hHc.tendsto _).comp (tt'.const_sub κ)
    rwa [sub_zero] at h
  have l₃ : Tendsto (fun s ↦ bmass n k (κ + s)) (𝓝[>] 0) (𝓝 (bmass n k κ)) := by
    have h := (hbc.tendsto _).comp (tid.const_add κ)
    rwa [add_zero] at h
  have l₄ : Tendsto (fun s ↦ bmass n k (κ - t s)) (𝓝[>] 0) (𝓝 (bmass n k κ)) := by
    have h := (hbc.tendsto _).comp (tt'.const_sub κ)
    rwa [sub_zero] at h
  have l₅ : Tendsto (fun s : ℝ ↦ c + e * s ^ 2) (𝓝[>] 0) (𝓝 c) := by
    simpa using ((tid.pow 2).const_mul e).const_add c
  have l₆ : Tendsto (fun s : ℝ ↦ (κ + s) * (1 - κ - s)) (𝓝[>] 0) (𝓝 (κ * (1 - κ))) := by
    simpa using (tid.const_add κ).mul (tid.const_sub (1 - κ))
  have main := (((l₁.add l₂).add ((l₃.add l₄).const_mul (1 - κ))).add
    (((s₁.sub s₂).sub (l₅.const_mul (bmass n k κ))).const_mul ((1 - κ) * κ))).sub
      ((l₆.mul l₃).const_mul w)
  have e₀ : 2 * binomTail n (k + 1) κ + (1 - κ) * bmass n k κ * (2 - κ * c) -
      w * (κ * (1 - κ) * bmass n k κ) = binomTail n (k + 1) κ + binomTail n (k + 1) κ +
      (1 - κ) * (bmass n k κ + bmass n k κ) + (1 - κ) * κ * (0 - 0 - bmass n k κ * c) -
      w * (κ * (1 - κ) * bmass n k κ) := by ring
  rw [e₀]
  apply main.congr'
  filter_upwards [hMev, self_mem_nhdsWithin] with s hs hs0
  have hs0' : (s : ℝ) ≠ 0 := ne_of_gt hs0
  have hs' := hs.ne'
  simp only [ht]
  field_simp
  ring

/-- For `0 < k < n` and `κ = k / n`, the stated reflection hypotheses give an upper bound for
`1 - 2 * binomTail n (k + 1) κ` in terms of the central mass. -/
private lemma reflect_bound {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ c e : ℝ} (hκ : κ = (k : ℝ) / n)
    (he : 0 ≤ e * (1 - 2 * κ))
    (hM : ∀ s ∈ Icc 0 (1 - κ), 0 < 1 + c * s + e * s ^ 3)
    (h2 : ∀ s ∈ Icc 0 (1 - κ), 2 * e * s ^ 3 < 1)
    (hpoly : ∀ s ∈ Ioo 0 (1 - κ), (1 + c * s + e * s ^ 3) * (κ * (1 + c * s + e * s ^ 3) - s) *
      ((1 - κ) * (1 + c * s + e * s ^ 3) + s) ≤ (1 - 2 * e * s ^ 3) * ((κ + s) * (1 - κ - s)))
    (hend : κ * (1 + c * (1 - κ) + e * (1 - κ) ^ 3) ≤ 1 - κ) :
    1 - 2 * binomTail n (k + 1) κ ≤ (1 - κ) * bmass n k κ *
      (2 - κ * c - 2 * κ * e * (κ * (1 - κ)) / (n + 2)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hκκ : 0 < κ * (1 - κ) := mul_pos hκ0 (by linarith)
  obtain ⟨s₁, ⟨hs₁0, hs₁1⟩, ht1, hMκ⟩ := reflect_root hκ0 hκ1 hM h2 hend
  have hbc := continuous_bmass n k
  have hHc := continuous_binomTail n (k + 1)
  have hn2 : (0 : ℝ) < n + 2 := by linarith
  let R := fun s ↦ binomTail n (k + 1) (κ + s) + (1 - κ) * ((κ / s + 1) * bmass n k (κ + s)) -
        2 * κ * (1 - κ) * e / (n + 2) * ((κ + s) * (1 - κ - s) * bmass n k (κ + s))
  let Q := fun t ↦ binomTail n (k + 1) (κ - t) - (1 - κ) * ((κ / t - 1) * bmass n k (κ - t))
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun s ↦ s / (1 + c * s + e * s ^ 3) := ⟨_, rfl⟩
  let G := fun s ↦ R s + Q (t s)
  have cR (s : ℝ) (hs : 0 < s) : ContinuousAt R s := by
    have : s ≠ 0 := hs.ne'
    unfold R
    fun_prop (disch := assumption)
  have cQ (s : ℝ) (hs : 0 < s) : ContinuousAt Q s := by
    have : s ≠ 0 := hs.ne'
    unfold Q
    fun_prop (disch := assumption)
  have hin (r : ℝ) (hr : r ∈ Icc 0 s₁) : r ∈ Icc 0 (1 - κ) := ⟨hr.1, hr.2.trans hs₁1⟩
  have tpos (s : ℝ) (hs : s ∈ Ioc 0 s₁) : 0 < t s := by
    rw [ht]; exact div_pos hs.1 (hM s (hin s (Ioc_subset_Icc_self hs)))
  have tlt (s : ℝ) (hs : s ∈ Ioo 0 s₁) : t s < κ := by
    rw [ht]
    have := hMκ s (Ioo_subset_Ico_self hs)
    have hMs := hM s (hin s (Ioo_subset_Icc_self hs))
    simp only
    rw [div_lt_iff₀ hMs]
    linarith
  have dt (r : ℝ) (hr : r ∈ Icc 0 s₁) :
      HasDerivAt t ((1 - 2 * e * r ^ 3) / (1 + c * r + e * r ^ 3) ^ 2) r := by
    rw [ht]; exact hasDerivAt_reflect (hM r (hin r hr))
  -- both parts have derivatives of the right sign
  have nonnegR (r : ℝ) (hr : r ∈ Ioo 0 (1 - κ)) :
      0 ≤ 2 * κ * (1 - κ) * e * (1 - 2 * κ) / (n + 2) * bmass n k (κ + r) := by
    apply mul_nonneg (div_nonneg _ hn2.le) (bmass_nonneg ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have := mul_nonneg hκκ.le he
    linarith
  have hGanti (s : ℝ) (hs : s ∈ Ioo 0 s₁) : G s₁ ≤ G s := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s s₁) _ _ _ (left_mem_Icc.mpr hs.2.le)
      (right_mem_Icc.mpr hs.2.le) hs.2.le
    · intro r hr
      have hr0 := hs.1.trans_le hr.1
      exact ((cR r hr0).add ((cQ _ (tpos r ⟨hr0, hr.2⟩)).comp
        (dt r ⟨hr0.le, hr.2⟩).continuousAt)).continuousWithinAt
    all_goals
      intro r hr
      rw [interior_Icc] at hr
      have hr0 := hs.1.trans hr.1
      have hr1 : r ∈ Ioo 0 s₁ := ⟨hr0, hr.2⟩
      have hr2 : r ∈ Ioo 0 (1 - κ) := ⟨hr0, hr.2.trans_le hs₁1⟩
      have d₁ := (hasDerivAt_right hk hkn hκ e hr2).add
        ((hasDerivAt_left hk hkn hκ ⟨tpos r (Ioo_subset_Ioc_self hr1), tlt r hr1⟩).comp r
          (dt r (Ioo_subset_Icc_self hr1)))
    · exact d₁.differentiableAt.differentiableWithinAt
    · refine (show deriv G r = _ from d₁.deriv).trans_le ?_
      have hMr := hM r (Ioo_subset_Icc_self hr2)
      have e₁ : κ * (1 - κ) * bmass n k (κ - t r) / t r ^ 2 *
          ((1 - 2 * e * r ^ 3) / (1 + c * r + e * r ^ 3) ^ 2) =
          κ * (1 - κ) * bmass n k (κ - t r) / r ^ 2 * (1 - 2 * e * r ^ 3) := by
        have : t r = r / (1 + c * r + e * r ^ 3) := by rw [ht]
        generalize bmass n k (κ - t r) = b
        rw [this]
        generalize 1 + c * r + e * r ^ 3 = m at hMr
        have hr0' := hr0.ne'
        have hMr' := hMr.ne'
        field_simp
      rw [e₁]
      have w₁ : bmass n k (κ - t r) ≤ bmass n k (κ + r) := by
        rw [ht]
        exact reflect_mass_le hk hkn hκ hr0 hr2.2
          (fun x hx ↦ hM x (hin x ⟨hx.1, hx.2.trans hr.2.le⟩))
          (fun x hx ↦ hMκ x ⟨hx.1, hx.2.trans_lt hr.2⟩) hpoly
      have w₂ := h2 r (Ioo_subset_Icc_self hr2)
      have w₄ : 0 ≤ κ * (1 - κ) / r ^ 2 * (1 - 2 * e * r ^ 3) *
          (bmass n k (κ + r) - bmass n k (κ - t r)) :=
        mul_nonneg (mul_nonneg (div_nonneg hκκ.le (sq_nonneg r)) (by linarith)) (by linarith)
      have w₅ := nonnegR r hr2
      have w₆ : κ * (1 - κ) / r ^ 2 * (1 - 2 * e * r ^ 3) *
          (bmass n k (κ + r) - bmass n k (κ - t r)) =
          κ * (1 - κ) * bmass n k (κ + r) / r ^ 2 * (1 - 2 * e * r ^ 3) -
          κ * (1 - κ) * bmass n k (κ - t r) / r ^ 2 * (1 - 2 * e * r ^ 3) := by ring
      linarith
  have hRanti : R (1 - κ) ≤ R s₁ := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s₁ (1 - κ)) _ _ _ (left_mem_Icc.mpr hs₁1)
      (right_mem_Icc.mpr hs₁1) hs₁1
    · intro r hr
      exact (cR r (hs₁0.trans_le hr.1)).continuousWithinAt
    all_goals
      intro r hr
      rw [interior_Icc] at hr
      have hr2 : r ∈ Ioo 0 (1 - κ) := ⟨hs₁0.trans hr.1, hr.2⟩
      have d₁ := hasDerivAt_right hk hkn hκ e hr2
    · exact d₁.differentiableAt.differentiableWithinAt
    · refine (show deriv R r = _ from d₁.deriv).trans_le ?_
      have w₂ := h2 r (Ioo_subset_Icc_self hr2)
      have w₃ : 0 ≤ bmass n k (κ + r) := bmass_nonneg ⟨by linarith [hr2.1], by linarith [hr2.2]⟩
      have w₄ : 0 ≤ κ * (1 - κ) * bmass n k (κ + r) / r ^ 2 * (1 - 2 * e * r ^ 3) :=
        mul_nonneg (div_nonneg (mul_nonneg hκκ.le w₃) (sq_nonneg r)) (by linarith)
      have w₅ := nonnegR r hr2
      linarith
  have hR1 : R (1 - κ) = 1 := by
    have h1 : bmass n k 1 = 0 := by
      simp [bmass, zero_pow (show n - k ≠ 0 by omega)]
    simp only [R]
    rw [add_sub_cancel, h1, binomTail_one_right (by omega)]
    ring
  have hQ1 : Q (t s₁) = 0 := by
    have h1 : bmass n k 0 = 0 := by simp [bmass, hk.ne']
    have h2 : t s₁ = κ := by rw [ht]; exact ht1
    simp only [Q]
    rw [h2, sub_self, h1, binomTail_zero_right (by omega)]
    ring
  have lim := reflect_limit hk hkn c e (2 * κ * (1 - κ) * e / (n + 2)) hκ
  have hfin := ge_of_tendsto lim (b := G s₁) (by
    filter_upwards [Ioo_mem_nhdsGT hs₁0] with s hs
    have := hGanti s hs
    simp only [G, R, Q, ht] at this ⊢
    exact this)
  have hG : G s₁ = R s₁ := by simp only [G]; rw [hQ1, add_zero]
  rw [hG] at hfin
  have e₀ : (1 - κ) * bmass n k κ * (2 - κ * c - 2 * κ * e * (κ * (1 - κ)) / (n + 2)) =
      (1 - κ) * bmass n k κ * (2 - κ * c) -
        2 * κ * (1 - κ) * e / (n + 2) * (κ * (1 - κ) * bmass n k κ) := by ring
  rw [e₀]
  linarith only [hRanti, hR1, hfin]

/-- For `0 < k < n` and `κ = k / n ≥ 1/2`, the lower tail at `κ` is at most `(1 + mass) / 2`. -/
lemma anchor_right {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : 1 / 2 ≤ κ) : 1 - binomTail n (k + 1) κ ≤ 1 / 2 + bmass n k κ / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hq : 0 < 1 - κ := by linarith
  have hv : 0 < κ * (1 - κ) := mul_pos hκ0 hq
  have key := reflect_bound hk hkn hκ (c := (1 - 2 * κ) / (κ * (1 - κ))) (e := 0) (by simp)
    (fun s hs ↦ by
      have : (1 - 2 * κ) / (κ * (1 - κ)) * s = (1 - 2 * κ) * s / (κ * (1 - κ)) := by ring
      rw [this, zero_mul, add_zero, ← sub_neg_eq_add, sub_pos, ← neg_div, div_lt_one hv]
      nlinarith only [hs.2, h, hκ1])
    (fun s _ ↦ by norm_num)
    (fun s hs ↦ by
      have e₁ : (1 + (1 - 2 * κ) / (κ * (1 - κ)) * s + 0 * s ^ 3) *
          (κ * (1 + (1 - 2 * κ) / (κ * (1 - κ)) * s + 0 * s ^ 3) - s) *
          ((1 - κ) * (1 + (1 - 2 * κ) / (κ * (1 - κ)) * s + 0 * s ^ 3) + s) =
          (κ + s) * (1 - κ - s) - (2 * κ - 1) * s * ((κ + s) * (1 - κ - s)) / (κ * (1 - κ)) := by
        field_simp
        ring
      rw [e₁]
      have : 0 ≤ (2 * κ - 1) * s * ((κ + s) * (1 - κ - s)) / (κ * (1 - κ)) := by
        apply div_nonneg _ hv.le
        exact mul_nonneg (mul_nonneg (by linarith) hs.1.le)
          (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2]))
      linarith only [this])
    (le_of_eq (by field_simp; ring))
  have e₂ : (1 - κ) * bmass n k κ * (2 - κ * ((1 - 2 * κ) / (κ * (1 - κ))) -
      2 * κ * 0 * (κ * (1 - κ)) / (n + 2)) = bmass n k κ := by
    field_simp
    ring
  rw [e₂] at key
  linarith

/-- For `0 < k < n` and `κ = k / n ≤ 1/2`, the lower tail at `κ` is at most
`1/2 + (2 - κ) / 3 * mass`. -/
lemma anchor_left {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h : κ ≤ 1 / 2) : 1 - binomTail n (k + 1) κ ≤ 1 / 2 + (2 - κ) / 3 * bmass n k κ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by linarith
  have hq : 0 < 1 - κ := by linarith
  have hv : 0 < κ * (1 - κ) := mul_pos hκ0 hq
  have hd : 0 ≤ 1 - 2 * κ := by linarith
  have hc : 0 ≤ 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) := by positivity
  have key := reflect_bound hk hkn hκ (c := 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ)))) (e := 0)
    (by simp)
    (fun s hs ↦ by have := mul_nonneg hc hs.1; linarith)
    (fun s _ ↦ by norm_num)
    (fun s hs ↦ by
      have e₁ : (1 + 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * s + 0 * s ^ 3) *
          (κ * (1 + 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * s + 0 * s ^ 3) - s) *
          ((1 - κ) * (1 + 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * s + 0 * s ^ 3) + s) =
          (κ + s) * (1 - κ - s) - 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * s ^ 3 *
            (1 + 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * (1 - 2 * κ) / 3) := by
        field_simp
        ring
      rw [e₁]
      have := mul_nonneg (mul_nonneg hc (pow_nonneg hs.1.le 3))
        (show 0 ≤ 1 + 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * (1 - 2 * κ) / 3 by positivity)
      linarith)
    (by
      have : κ * (1 + 2 * (1 - 2 * κ) / (3 * (κ * (1 - κ))) * (1 - κ) + 0 * (1 - κ) ^ 3) =
        κ + 2 * (1 - 2 * κ) / 3 := by field_simp; ring
      rw [this]
      linarith)
  have e₂ : (1 - κ) * bmass n k κ * (2 - κ * (2 * (1 - 2 * κ) / (3 * (κ * (1 - κ)))) -
      2 * κ * 0 * (κ * (1 - κ)) / (n + 2)) = 2 * ((2 - κ) / 3 * bmass n k κ) := by
    field_simp
    ring
  rw [e₂] at key
  linarith

/-- The polynomial inequality for the cubic correction of the reflection when `0 ≤ d ≤ 1/3`,
`0 ≤ s ≤ 2/3` and `0 < w ≤ 9/2`. -/
private lemma reflect_poly {d s w : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 3) (hs : 0 ≤ s) (hs1 : s ≤ 2 / 3)
    (hw : 0 < w) (hw1 : w ≤ 9 / 2) :
    0 ≤ 1 / 24 + w * (4 * d ^ 2 / 27 - (4 * d * s - 3 * s ^ 2) / 8) -
      d * s ^ 3 * (3 * w ^ 2 + d * s * w ^ 3) / 64 - d ^ 2 * s ^ 6 * w ^ 4 / 512 := by
  have h₁ : d * s ^ 3 * (3 * w ^ 2) ≤ w * (d * s ^ 2 * 9) := by
    have : s * w ≤ 3 := by nlinarith
    have h := mul_le_mul_of_nonneg_left this (show 0 ≤ 3 * w * (d * s ^ 2) by positivity)
    nlinarith
  have h₂ : d * s ^ 3 * (d * s * w ^ 3) ≤ w * (d ^ 2 * s ^ 2 * 9) := by
    have h : (s * w) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ w * (d ^ 2 * s ^ 2) by positivity)
    linarith only [h']
  have h₃ : d ^ 2 * s ^ 6 * w ^ 4 ≤ w * (d ^ 2 * s ^ 2 * 18) := by
    have h : (s * w) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ w * (d ^ 2 * s ^ 3) by positivity)
    have h₄ : w * (d ^ 2 * s ^ 2) * s ≤ w * (d ^ 2 * s ^ 2) * (2 / 3) :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    linarith only [h', h₄]
  have h₅ : w / 108 ≤ 1 / 24 := by linarith
  have key : 0 ≤ 1 / 108 + 4 * d ^ 2 / 27 - (4 * d * s - 3 * s ^ 2) / 8 - d * s ^ 2 * 9 / 64 -
      d ^ 2 * s ^ 2 * 9 / 64 - d ^ 2 * s ^ 2 * 18 / 512 := by
    have hA : 0 ≤ 3 / 8 - 9 / 64 * d - 45 / 256 * d ^ 2 := by nlinarith only [hd, hd1]
    have h₇ := mul_nonneg hA (sq_nonneg (s - 4 / 5 * d))
    have h₈ : 0 ≤ d * s := mul_nonneg hd hs
    have h₉ : d * s ≤ d * (2 / 3) := mul_le_mul_of_nonneg_left hs1 hd
    nlinarith only [mul_nonneg hd h₈, mul_nonneg h₈ (sub_nonneg.mpr hd1), mul_nonneg (sq_nonneg d)
      (sub_nonneg.mpr hd1), mul_nonneg hd (sub_nonneg.mpr hd1), h₇]
  have h₆ := mul_nonneg hw.le key
  linarith only [hw1, h₁, h₂, h₃, h₆]

/-- A refinement of `anchor_left` for `0 < k < n` and `1/3 ≤ κ = k / n ≤ 1/2`. -/
lemma anchor_sharp {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (h3 : 1 / 3 ≤ κ) (h : κ ≤ 1 / 2) :
    1 - binomTail n (k + 1) κ ≤
      1 / 2 + ((2 - κ) / 3 - (1 - 2 * κ) / (8 * (n + 2))) * bmass n k κ := by
  have hκ0 : 0 < κ := by linarith
  have hq : 0 < 1 - κ := by linarith
  have hv : 0 < κ * (1 - κ) := mul_pos hκ0 hq
  have hv1 : 2 / 9 ≤ κ * (1 - κ) := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - 2 * κ := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = κ * (1 - κ) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 / 3 := by linarith
  rw [← hv'] at hv hv1
  have hc : 0 ≤ 2 * d / (3 * v) := by positivity
  have he : 0 ≤ d / (8 * v ^ 2) := by positivity
  have key := reflect_bound hk hkn hκ (c := 2 * d / (3 * v)) (e := d / (8 * v ^ 2))
    (by rw [← hd]; positivity)
    (fun s hs ↦ by
      have := mul_nonneg hc hs.1
      have := mul_nonneg he (pow_nonneg hs.1 3)
      linarith)
    (fun s hs ↦ by
      have h₁ : s ^ 3 ≤ (2 / 3) ^ 3 := pow_le_pow_left₀ hs.1 (by linarith [hs.2]) 3
      have h₂ : (2 / 9 : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by norm_num) hv1 2
      have h₃ : 2 * (d / (8 * v ^ 2)) * s ^ 3 = d * s ^ 3 / (4 * v ^ 2) := by field_simp; ring
      rw [h₃, div_lt_one (by positivity)]
      linarith only [mul_le_mul hd1 h₁ (pow_nonneg hs.1 3) (by norm_num), h₂])
    (fun s hs ↦ by
      have h₁ := reflect_poly hd0 hd1 hs.1.le (by linarith [hs.2]) (inv_pos.mpr hv)
        (by rw [inv_le_comm₀ hv (by norm_num)]; linarith)
      have h₂ := mul_nonneg (mul_nonneg (pow_nonneg hs.1.le 3) (div_nonneg hd0 hv.le)) h₁
      rw [← sub_nonneg]
      refine h₂.trans_eq ?_
      have e₁ (M y : ℝ) : (1 - y) * ((κ + s) * (1 - κ - s)) - M * (κ * M - s) * ((1 - κ) * M + s) =
          (1 - y) * (v + d * s - s ^ 2) - M * (v * M ^ 2 - d * s * M - s ^ 2) := by
        rw [hv', hd]; ring
      rw [e₁]
      have hv0 := hv.ne'
      field_simp
      ring)
    (by
      have h₁ : κ * (1 + 2 * d / (3 * v) * (1 - κ) + d / (8 * v ^ 2) * (1 - κ) ^ 3) =
          κ + 2 * d / 3 + d * ((1 - κ) / κ) / 8 := by
        rw [hv']
        field_simp
      have h₂ : (1 - κ) / κ ≤ 2 := by rw [div_le_iff₀ hκ0]; linarith
      rw [h₁]
      linarith only [mul_le_mul_of_nonneg_left h₂ hd0, h, hd])
  have e₂ : (1 - κ) * bmass n k κ * (2 - κ * (2 * d / (3 * v)) -
      2 * κ * (d / (8 * v ^ 2)) * (κ * (1 - κ)) / (n + 2)) =
        2 * (((2 - κ) / 3 - (1 - 2 * κ) / (8 * (n + 2))) * bmass n k κ) := by
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [hd, hv']
    field_simp
    ring
  rw [e₂] at key
  linarith

/-- Stirling's bound for the binomial mass at `k` when `0 < k < n` and the success probability is
`k / n`. -/
lemma central_mass_le {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n) :
    √(2 * π) * √(n * (κ * (1 - κ))) * bmass n k κ ≤
      exp (1 / (12 * n) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1)) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = k + l := ⟨n - k, by omega⟩
  have hl : 0 < l := by omega
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hn' : (0 : ℝ) < k + l := by positivity
  have hq : 1 - κ = l / (k + l) := by rw [hκ]; push_cast; field_simp; ring
  have h₁ := (stirlingRemainder_strict_bounds (k + l) (by omega)).2
  have h₂ := (stirlingRemainder_strict_bounds k hk).1
  have h₃ := (stirlingRemainder_strict_bounds l hl).1
  have e₁ := log_factorial_stirlingRemainder (k + l) (by omega)
  have e₂ := log_factorial_stirlingRemainder k hk
  have e₃ := log_factorial_stirlingRemainder l hl
  rw [bmass, Nat.add_sub_cancel_left, Nat.cast_add_choose, hq, hκ]
  push_cast at *
  rw [← log_le_iff_le_exp (by positivity)]
  simp (disch := positivity) only [log_mul, log_div, log_sqrt, log_pow] at *
  have e₄ : 1 / (12 * ((k : ℝ) + l - k) + 1) = 1 / (12 * l + 1) := by ring_nf
  rw [e₄]
  rw [e₁, e₂, e₃]
  linarith only [h₂, h₃, h₁]

/-- For `0 < k < n` and `κ = k / n`, the binomial mass at `k` is at most
`1 / √(2 π n κ (1 - κ))`. -/
lemma central_mass_le_one {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ}
    (hκ : κ = (k : ℝ) / n) :
    √(2 * π) * √(n * (κ * (1 - κ))) * bmass n k κ ≤ 1 := by
  refine (central_mass_le hk hkn hκ).trans (exp_le_one_iff.mpr ?_)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have h₁ : 1 / (12 * n : ℝ) ≤ 1 / (12 * k + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₂ : 0 ≤ 1 / (12 * ((n : ℝ) - k) + 1) := div_nonneg zero_le_one (by linarith)
  linarith

/-! ### The tail right of `k / n` -/

/-- The polynomial inequality for `mass_growth` when `0 < κ ≤ 1/2`, `0 ≤ θ ≤ 3/4` and
`0 ≤ z ≤ κ * θ`. -/
private lemma growth_poly {κ θ z : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 3 / 4)
    (hz : 0 ≤ z) (hzκ : z ≤ κ * θ) :
    0 ≤ 4 * κ ^ 2 - 7 * κ * θ + 2 * θ + θ ^ 2 + z * (4 * κ - 3 * θ) := by
  rcases le_total (3 * θ) (4 * κ) with h | h
  · have h₁ := mul_nonneg hz (sub_nonneg.mpr h)
    nlinarith only [hκ2, hθ, hz, h]
  · have h₁ : z * (3 * θ - 4 * κ) ≤ κ * θ * (3 * θ - 4 * κ) :=
      mul_le_mul_of_nonneg_right hzκ (by linarith)
    nlinarith only [sq_nonneg (θ - κ), mul_nonneg (mul_nonneg hκ.le hθ) (sub_nonneg.mpr hθ1),
      mul_nonneg hθ (sub_nonneg.mpr hκ2), hκ, hz, hzκ]

/-- For `0 < k < n`, `κ = k / n ≤ 1/2`, `0 ≤ n * z ≤ 3/4` and `κ + z < 1`, an explicit quadratic
lower bound for the beta density at `κ + z`. -/
private lemma mass_growth {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (hκ2 : κ ≤ 1 / 2) {z : ℝ} (hz : 0 ≤ z) (hz1 : n * z ≤ 3 / 4) (hz2 : κ + z < 1) :
    n * bmass n k κ * (1 + z / (1 - κ) - n * z ^ 2 / (2 * (κ * (1 - κ)))) ≤
      (n - k) * bmass n k (κ + z) / (1 - (κ + z)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hq : 0 < 1 - κ := by linarith
  have hv := mul_pos hκ0 hq
  have hnk : (0 : ℝ) < n - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hnκ : 1 ≤ n * κ := by rw [← hk']; exact_mod_cast hk
  have h01 (x : ℝ) (hx : x ∈ Icc 0 z) : κ + x ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let P := fun x : ℝ ↦ 1 + x / (1 - κ) - n * x ^ 2 / (2 * (κ * (1 - κ)))
  have hg (x : ℝ) (hx : x ∈ Icc 0 z) : 0 < (n - k) * bmass n k (κ + x) / (1 - (κ + x)) :=
    div_pos (mul_pos hnk (bmass_pos hkn.le (h01 x hx))) (sub_pos.mpr (h01 x hx).2)
  rcases le_or_gt (P z) 0 with hP | hP
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn.le
      (bmass_nonneg ⟨hκ0.le, by linarith⟩)) hP).trans (hg z (right_mem_Icc.mpr hz)).le
  have hPx (x : ℝ) (hx : x ∈ Icc 0 z) : 0 < P x := by
    rcases hz.eq_or_lt with h0 | h0
    · have : x = 0 := le_antisymm (h0 ▸ hx.2) hx.1
      simp [P, this]
    have h₁ : z * P x = x * P z + (z - x) * (1 + n * (x * z) / (2 * (κ * (1 - κ)))) := by
      simp only [P]
      field_simp
      ring
    have h₂ : 0 ≤ (z - x) * (n * (x * z) / (2 * (κ * (1 - κ)))) :=
      mul_nonneg (sub_nonneg.mpr hx.2)
        (div_nonneg (mul_nonneg hn.le (mul_nonneg hx.1 hz)) (by linarith))
    have h₃ : 0 < x * P z + (z - x) := by
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · have := mul_pos h hP
        linarith [hx.2]
    have h₄ : 0 < z * P x := by rw [h₁]; linarith
    exact (pos_iff_pos_of_mul_pos h₄).mp h0
  let L := fun x ↦ log (bmass n k (κ + x)) - log (1 - (κ + x)) - log (P x)
  have dL (x : ℝ) (hx : x ∈ Icc 0 z) : HasDerivAt L
      ((k - n * (κ + x)) / ((κ + x) * (1 - (κ + x))) + 1 / (1 - (κ + x)) -
        (1 / (1 - κ) - n * x / (κ * (1 - κ))) / P x) x := by
    have hb := bmass_pos hkn.le (h01 x hx)
    have h₁ := ((hasDerivAt_bmass hkn.le (h01 x hx)).comp x
      ((hasDerivAt_id x).const_add κ)).log hb.ne'
    have h₂ := (((hasDerivAt_id x).const_add κ).const_sub 1).log (sub_pos.mpr (h01 x hx).2).ne'
    have h₃ : HasDerivAt P (1 / (1 - κ) - n * x / (κ * (1 - κ))) x := by
      refine ((((hasDerivAt_id x).div_const (1 - κ)).const_add 1).sub
        (((hasDerivAt_pow 2 x).const_mul (n : ℝ)).div_const (2 * (κ * (1 - κ))))).congr_deriv ?_
      norm_num
      field_simp
    refine ((h₁.sub h₂).sub (h₃.log (hPx x hx).ne')).congr_deriv ?_
    simp only [Function.comp_apply, id]
    field_simp
    ring
  have hL : L 0 ≤ L z := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun r hr ↦ (dL r hr).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
    · intro r hr
      rw [interior_Icc] at hr
      exact (dL r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      rw [(dL x hx').deriv, sub_nonneg]
      have hP0 := hPx x hx'
      have a₁ := (h01 x hx').1
      have a₂ := sub_pos.mpr (h01 x hx').2
      have e₁ : (k - n * (κ + x)) / ((κ + x) * (1 - (κ + x))) + 1 / (1 - (κ + x)) =
          (κ + x - n * x) / ((κ + x) * (1 - (κ + x))) := by
        rw [hk']; field_simp; ring
      have e₂ : 1 / (1 - κ) - n * x / (κ * (1 - κ)) = (κ - n * x) / (κ * (1 - κ)) := by
        field_simp
      have e₃ : P x = (2 * (κ * (1 - κ)) + 2 * κ * x - n * x ^ 2) / (2 * (κ * (1 - κ))) := by
        simp only [P]; field_simp
      rw [e₁, div_le_div_iff₀ hP0 (mul_pos a₁ a₂), e₂, e₃, div_mul_eq_mul_div, mul_div_assoc',
        div_le_div_iff₀ hv (by linarith)]
      have hxn : x ≤ κ * (n * x) := by nlinarith only [hx.1, hnκ]
      have key := growth_poly hκ0 hκ2 (mul_nonneg hn.le hx.1.le)
        ((mul_le_mul_of_nonneg_left hx.2.le hn.le).trans hz1) hx.1.le hxn
      have h₅ := mul_nonneg (mul_nonneg hv.le hx.1.le) key
      linarith only [h₅]
  have hz' := right_mem_Icc.mpr hz
  have h0' := left_mem_Icc.mpr hz
  have h₁ : log (n * bmass n k κ * P z) ≤ log ((n - k) * bmass n k (κ + z) / (1 - (κ + z))) := by
    have hb := bmass_pos hkn.le (h01 z hz')
    have hb0 := bmass_pos hkn.le (h01 0 h0')
    have hq' := sub_pos.mpr (h01 z hz').2
    rw [add_zero] at hb0
    have e : (n - k : ℝ) = n * (1 - κ) := by rw [hk']; ring
    simp only [L, P, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, log_one] at hL
    rw [e]
    have hP' := hP
    simp only [P] at hP' ⊢
    simp (disch := positivity) only [log_mul, log_div]
    linarith
  exact (log_le_log_iff (mul_pos (mul_pos hn (bmass_pos hkn.le ⟨hκ0, by linarith⟩)) hP)
    (hg z hz')).mp h₁

/-- A cubic lower bound for upper-tail growth from `κ` to `κ + z`, for `0 < k < n`,
`κ = k / n ≤ 1/2`, `0 ≤ n * z ≤ 3/4` and `κ + z < 1`. -/
lemma tail_growth {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (hκ2 : κ ≤ 1 / 2) {z : ℝ} (hz : 0 ≤ z) (hz1 : n * z ≤ 3 / 4) (hz2 : κ + z < 1) :
    bmass n k κ * (n * z + n * z ^ 2 / (2 * (1 - κ)) - n ^ 2 * z ^ 3 / (6 * (κ * (1 - κ)))) ≤
      binomTail n (k + 1) (κ + z) - binomTail n (k + 1) κ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hq : 0 < 1 - κ := by linarith
  let G := fun x ↦ binomTail n (k + 1) (κ + x) - bmass n k κ *
    (n * x + n * x ^ 2 / (2 * (1 - κ)) - n ^ 2 * x ^ 3 / (6 * (κ * (1 - κ))))
  have dG (x : ℝ) (hx : x ∈ Icc 0 z) : HasDerivAt G
      ((n - k) * bmass n k (κ + x) / (1 - (κ + x)) -
        n * bmass n k κ * (1 + x / (1 - κ) - n * x ^ 2 / (2 * (κ * (1 - κ))))) x := by
    have h₁ := (hasDerivAt_tail hkn (show κ + x < 1 by linarith [hx.2])).comp x
      ((hasDerivAt_id x).const_add κ)
    have h₂ := ((((hasDerivAt_id x).const_mul (n : ℝ)).add
      (((hasDerivAt_pow 2 x).const_mul (n : ℝ)).div_const (2 * (1 - κ)))).sub
      (((hasDerivAt_pow 3 x).const_mul ((n : ℝ) ^ 2)).div_const (6 * (κ * (1 - κ))))).const_mul
        (bmass n k κ)
    refine (h₁.sub h₂).congr_deriv ?_
    norm_num
    field_simp
    ring
  have h : G 0 ≤ G z := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun r hr ↦ (dG r hr).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
    all_goals
      intro r hr
      rw [interior_Icc] at hr
      have hr' := Ioo_subset_Icc_self hr
    · exact (dG r hr').differentiableAt.differentiableWithinAt
    · rw [(dG r hr').deriv, sub_nonneg]
      exact mass_growth hk hkn hκ hκ2 hr.1.le
        ((mul_le_mul_of_nonneg_left hr.2.le hn.le).trans hz1) (by linarith [hr.2])
  simp only [G, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h
  linarith

/-- If `a ≤ b`, `f` and `g` have derivatives on `[a, b]`, and `f' ≤ g'` on `(a, b)`, then
`f b - f a ≤ g b - g a`. -/
lemma sub_le_sub_of_deriv {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Ioo a b, f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have hm : (fun x ↦ g x - f x) a ≤ (fun x ↦ g x - f x) b := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx ↦ ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
    · exact ((hg x hx').sub (hf x hx')).differentiableAt.differentiableWithinAt
    · rw [((hg x hx').sub (hf x hx')).deriv]
      exact sub_nonneg.mpr (h x hx)
  simp only at hm
  linarith

/-- A linear lower bound for upper-tail growth from `κ` to `κ + z`, for `0 < k < n`, `κ = k / n`,
`0 ≤ n * z ≤ κ` and `κ + z < 1`. -/
lemma tail_growth_linear {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : n * z ≤ κ) (hz2 : κ + z < 1) :
    n * bmass n k κ * z ≤ binomTail n (k + 1) (κ + z) - binomTail n (k + 1) κ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by linarith
  have hnk : (0 : ℝ) < n - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have h01 (x : ℝ) (hx : x ∈ Icc 0 z) : κ + x ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx1 (x : ℝ) (hx : x ∈ Icc 0 z) : n * x ≤ κ + x := by
    have := mul_le_mul_of_nonneg_left hx.2 hn.le
    linarith [hx.1]
  -- the density is increasing
  let L := fun x ↦ log (bmass n k (κ + x)) - log (1 - (κ + x))
  have dL (x : ℝ) (hx : x ∈ Icc 0 z) : HasDerivAt L
      ((κ + x - n * x) / ((κ + x) * (1 - (κ + x)))) x := by
    have hb := bmass_pos hkn.le (h01 x hx)
    have a₁ := (h01 x hx).1
    have a₂ := sub_pos.mpr (h01 x hx).2
    have h₁ := ((hasDerivAt_bmass hkn.le (h01 x hx)).comp x
      ((hasDerivAt_id x).const_add κ)).log hb.ne'
    have h₂ := (((hasDerivAt_id x).const_add κ).const_sub 1).log a₂.ne'
    refine (h₁.sub h₂).congr_deriv ?_
    simp only [Function.comp_apply, id]
    rw [hk']
    field_simp
    ring
  have hg (x : ℝ) (hx : x ∈ Icc 0 z) :
      n * bmass n k κ ≤ (n - k) * bmass n k (κ + x) / (1 - (κ + x)) := by
    have hL : L 0 ≤ L x := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun r hr ↦ (dL r hr).continuousAt.continuousWithinAt) _ _
        (left_mem_Icc.mpr hz) hx hx.1
      all_goals
        intro r hr
        rw [interior_Icc] at hr
        have hr' := Ioo_subset_Icc_self hr
      · exact (dL r hr').differentiableAt.differentiableWithinAt
      · rw [(dL r hr').deriv]
        exact div_nonneg (sub_nonneg.mpr (hx1 r hr'))
          (mul_pos (h01 r hr').1 (sub_pos.mpr (h01 r hr').2)).le
    have hb := bmass_pos hkn.le (h01 x hx)
    have hb0 := bmass_pos hkn.le ⟨hκ0, hκ1⟩
    have hq : 0 < 1 - κ := by linarith
    have hq' := sub_pos.mpr (h01 x hx).2
    simp only [L, add_zero] at hL
    rw [← log_div hb0.ne' hq.ne', ← log_div hb.ne' hq'.ne'] at hL
    have h₁ := (log_le_log_iff (div_pos hb0 hq) (div_pos hb hq')).mp hL
    have h₂ := mul_le_mul_of_nonneg_left h₁ hnk.le
    calc n * bmass n k κ = (n - k) * (bmass n k κ / (1 - κ)) := by rw [hk']; field_simp
      _ ≤ _ := h₂
      _ = _ := by ring
  have h := sub_le_sub_of_deriv (f := fun x ↦ n * bmass n k κ * x) (f' := fun _ ↦ n * bmass n k κ)
    (g := fun x ↦ binomTail n (k + 1) (κ + x))
    (g' := fun x ↦ (n - k) * bmass n k (κ + x) / (1 - (κ + x)) * 1) hz
    (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul (n * bmass n k κ))
    (fun x hx ↦ (hasDerivAt_tail hkn (h01 x hx).2).comp x ((hasDerivAt_id x).const_add κ))
    (fun x hx ↦ by rw [mul_one]; exact hg x (Ioo_subset_Icc_self hx))
  simpa using h

/-! ### The normal approximation left of `k / n` -/

/-- The derivative of the standard normal distribution function. -/
lemma hasDerivAt_normal (x : ℝ) :
    HasDerivAt (fun y ↦ cdf (gaussianReal 0 1) y) ((√(2 * π))⁻¹ * exp (-(x ^ 2 / 2))) x := by
  simpa [gaussianPDFReal, neg_div] using hasDerivAt_stdNormal_cdf x

/-- The ratio `n * (κ - p) / √(n p (1 - p))`. For `n > 0`, `0 < p < 1` and `κ = k / n`, this is the
standardized displacement of `k` from the binomial mean. -/
noncomputable def zscore (n : ℕ) (κ p : ℝ) : ℝ := n * (κ - p) / √(n * (p * (1 - p)))

private lemma hasDerivAt_zscore {n : ℕ} (hn : 0 < n) {κ p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (zscore n κ)
      (-(n * (p + κ - 2 * κ * p) / (2 * (p * (1 - p)) * √(n * (p * (1 - p)))))) p := by
  have hv := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := mul_pos hn' hv
  have i := hasDerivAt_id p
  have d₁ := ((i.const_sub κ).const_mul (n : ℝ))
  have d₂ := ((i.mul (i.const_sub 1)).const_mul (n : ℝ)).sqrt (by simpa using hs.ne')
  have hr := sqrt_pos.mpr hs
  refine (d₁.div d₂ (by simpa using hr.ne')).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  have h₁ : √(n * (p * (1 - p))) ^ 2 = n * (p * (1 - p)) := sq_sqrt hs.le
  rw [h₁]
  have hr' := hr.ne'
  have a₁ := hp.1.ne'
  have a₂ := (sub_pos.mpr hp.2).ne'
  have a₃ := hn'.ne'
  generalize √(n * (p * (1 - p))) = r at *
  field_simp
  linear_combination -2 * h₁

/-- For `κ < 1`, the weight in the sign analysis of the logarithmic derivative is nondecreasing on
`(0, min κ (1/2))`. -/
private lemma weight_mono {κ a b : ℝ} (hκ1 : κ < 1) (ha : 0 < a) (hab : a ≤ b) (hbκ : b < κ)
    (hb : b < 1 / 2) :
    2 * (a * (1 - a)) + 2 * κ * (a * (1 - a)) / (1 - 2 * a) +
        (1 - 2 * κ) * (a * (1 - a)) * (κ - a) / (κ + a - 2 * κ * a) ≤
      2 * (b * (1 - b)) + 2 * κ * (b * (1 - b)) / (1 - 2 * b) +
        (1 - 2 * κ) * (b * (1 - b)) * (κ - b) / (κ + b - 2 * κ * b) := by
  have hκ0 : 0 < κ := ha.trans (hab.trans_lt hbκ)
  have hb0 : 0 < b := ha.trans_le hab
  have hea : 0 < κ + a - 2 * κ * a := by
    nlinarith [mul_pos hκ0 (show 0 < 1 - a by linarith), mul_pos (sub_pos.mpr hκ1) ha]
  have heb : 0 < κ + b - 2 * κ * b := by
    nlinarith [mul_pos hκ0 (show 0 < 1 - b by linarith), mul_pos (sub_pos.mpr hκ1) hb0]
  have h2a : 0 < 1 - 2 * a := by linarith
  have h2b : 0 < 1 - 2 * b := by linarith
  have hee := mul_pos hea heb
  have h22 := mul_pos h2a h2b
  have hab0 := mul_pos ha hb0
  set Z := κ * (κ - (1 + κ) * (a + b) + (a ^ 2 + a * b + b ^ 2)) +
    (1 - 2 * κ) * (a * b) * (a + b - 1 - κ) with hZ
  rw [← sub_nonneg]
  have key : 2 * (b * (1 - b)) + 2 * κ * (b * (1 - b)) / (1 - 2 * b) +
        (1 - 2 * κ) * (b * (1 - b)) * (κ - b) / (κ + b - 2 * κ * b) -
      (2 * (a * (1 - a)) + 2 * κ * (a * (1 - a)) / (1 - 2 * a) +
        (1 - 2 * κ) * (a * (1 - a)) * (κ - a) / (κ + a - 2 * κ * a)) =
      (b - a) *
      (2 * (1 - a - b) + 2 * κ * ((1 - a - b + 2 * (a * b)) / ((1 - 2 * a) * (1 - 2 * b))) +
        (1 - 2 * κ) * (Z / ((κ + a - 2 * κ * a) * (κ + b - 2 * κ * b)))) := by
    have t₂ : b * (1 - b) / (1 - 2 * b) - a * (1 - a) / (1 - 2 * a) =
        (b - a) * ((1 - a - b + 2 * (a * b)) / ((1 - 2 * a) * (1 - 2 * b))) := by
      rw [div_sub_div _ _ h2b.ne' h2a.ne', ← mul_div_assoc,
        div_eq_div_iff (mul_pos h2b h2a).ne' h22.ne']
      ring
    have t₃ : b * (1 - b) * (κ - b) / (κ + b - 2 * κ * b) -
        a * (1 - a) * (κ - a) / (κ + a - 2 * κ * a) =
        (b - a) * (Z / ((κ + a - 2 * κ * a) * (κ + b - 2 * κ * b))) := by
      rw [div_sub_div _ _ heb.ne' hea.ne', ← mul_div_assoc,
        div_eq_div_iff (mul_pos heb hea).ne' hee.ne', hZ]
      ring
    linear_combination 2 * κ * t₂ + (1 - 2 * κ) * t₃
  rw [key]
  apply mul_nonneg (sub_nonneg.mpr hab)
  have h₁ : 1 ≤ (1 - a - b + 2 * (a * b)) / ((1 - 2 * a) * (1 - 2 * b)) := by
    rw [le_div_iff₀ h22]
    linarith only [mul_pos ha (show 0 < 1 - b by linarith only [hb]),
      mul_pos hb0 (show 0 < 1 - a by linarith only [hab, hb])]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * κ by linarith only [hκ0])
  rcases le_total κ (1 / 2) with h | h
  · have hδ : 0 ≤ 1 - 2 * κ := by linarith only [h]
    have h₃ : -2 ≤ Z / ((κ + a - 2 * κ * a) * (κ + b - 2 * κ * b)) := by
      rw [le_div_iff₀ hee, hZ]
      linarith only [mul_nonneg (mul_nonneg hκ0.le (add_pos ha hb0).le) hδ,
        mul_nonneg hκ0.le (show 0 ≤ 2 * κ - a - b by linarith only [hab, hbκ]),
        mul_nonneg hκ0.le (add_nonneg (sq_nonneg a) (sq_nonneg b)),
        mul_nonneg (mul_nonneg hab0.le hδ) (add_pos ha hb0).le,
        mul_nonneg hab0.le (sq_nonneg (κ - 3 / 10)), hab0]
    linarith only [mul_le_mul_of_nonneg_left h₃ hδ, h₂, hab, hbκ, hκ0]
  · have hδ : 0 ≤ 2 * κ - 1 := by linarith only [h]
    have h₃ : Z / ((κ + a - 2 * κ * a) * (κ + b - 2 * κ * b)) ≤ 1 := by
      rw [div_le_iff₀ hee, hZ]
      have h₅ : 0 < 2 - κ - a - b := by linarith only [hκ1, hab, hb]
      linarith only [mul_pos h₅ (add_pos (mul_pos hκ0 ha) (mul_pos hb0 hea)), mul_pos hκ0 hab0]
    linarith only [mul_le_mul_of_nonneg_left h₃ hδ, h₂, hab, hb]

/-- For `0 < k < n`, `κ = k / n`, `0 < p < κ` and `p ≤ p₁ ≤ κ`, assuming the scaled central mass is
at most one, the one-sided error at `p` is nonpositive or at most that at `p₁`. -/
lemma left_dichotomy_aux {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (hb : √(2 * π) * √(n * (κ * (1 - κ))) * bmass n k κ ≤ 1) {p p₁ : ℝ} (hp : p ∈ Ioo 0 κ)
    (hpp : p ≤ p₁) (hp₁ : p₁ ≤ κ) :
    1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p) ≤ 0 ∨
      1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p) ≤
        1 - binomTail n (k + 1) p₁ - cdf (gaussianReal 0 1) (zscore n κ p₁) := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one hn]; exact_mod_cast hkn
  have hnk : (0 : ℝ) < n - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have h01 (x : ℝ) (hx : x ∈ Ioc 0 κ) : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt hκ1⟩
  have he (x : ℝ) (hx : x ∈ Ioc 0 κ) : 0 < x + κ - 2 * κ * x := by
    linarith only [mul_pos hκ0 (show 0 < 1 - x by linarith [hx.2]), mul_pos (sub_pos.mpr hκ1) hx.1]
  let S := fun x ↦ 1 - binomTail n (k + 1) x - cdf (gaussianReal 0 1) (zscore n κ x)
  let M := fun x ↦ (√(2 * π))⁻¹ * exp (-(zscore n κ x ^ 2 / 2)) *
    (n * (x + κ - 2 * κ * x) / (2 * (x * (1 - x)) * √(n * (x * (1 - x)))))
  let g := fun x ↦ (n - k) * bmass n k x / (1 - x)
  have hg (x : ℝ) (hx : x ∈ Ioc 0 κ) : 0 < g x :=
    div_pos (mul_pos hnk (bmass_pos hkn.le (h01 x hx))) (sub_pos.mpr (h01 x hx).2)
  have hM (x : ℝ) (hx : x ∈ Ioc 0 κ) : 0 < M x := by
    have h₁ := he x hx
    have h₂ := mul_pos (h01 x hx).1 (sub_pos.mpr (h01 x hx).2)
    positivity
  have dS (x : ℝ) (hx : x ∈ Ioc 0 κ) : HasDerivAt S (M x - g x) x := by
    have h₁ := (hasDerivAt_normal (zscore n κ x)).comp x (hasDerivAt_zscore (κ := κ) hn0 (h01 x hx))
    refine (((hasDerivAt_tail hkn (h01 x hx).2).const_sub 1).sub h₁).congr_deriv ?_
    simp only [M, g]
    ring
  let L := fun x ↦ -(n * (κ - x) ^ 2 / (2 * (x * (1 - x)))) + log (x + κ - 2 * κ * x) -
    3 / 2 * log x - 1 / 2 * log (1 - x) - log (bmass n k x)
  let dL := fun x ↦ n * (κ - x) * (x + κ - 2 * κ * x) / (2 * (x * (1 - x)) ^ 2) +
    (1 - 2 * κ) / (x + κ - 2 * κ * x) - 3 / 2 * (1 / x) + 1 / 2 * (1 / (1 - x)) -
      (n * (κ - x)) / (x * (1 - x))
  have hdL (x : ℝ) (hx : x ∈ Ioc 0 κ) : HasDerivAt L (dL x) x := by
    have i := hasDerivAt_id x
    have hx01 := h01 x hx
    have hv := mul_pos hx01.1 (sub_pos.mpr hx01.2)
    have hb := bmass_pos hkn.le hx01
    have d₁ := ((((i.const_sub κ).pow 2).const_mul (n : ℝ)).div
      ((i.mul (i.const_sub 1)).const_mul 2) (by simpa using hv.ne')).neg
    have d₂ := ((i.add_const κ).sub (i.const_mul (2 * κ))).log (by simpa using (he x hx).ne')
    have d₃ := (i.log hx01.1.ne').const_mul (3 / 2)
    have d₄ := ((i.const_sub 1).log (sub_pos.mpr hx01.2).ne').const_mul (1 / 2)
    have d₅ := (hasDerivAt_bmass hkn.le hx01).log hb.ne'
    refine ((((d₁.add d₂).sub d₃).sub d₄).sub d₅).congr_deriv ?_
    simp only [id, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, dL, hk']
    have a₁ := hx01.1.ne'
    have a₂ := (sub_pos.mpr hx01.2).ne'
    have a₃ := hb.ne'
    have a₄ := (he x hx).ne'
    have e₁ : -((n * (((2 : ℕ) : ℝ) * (κ - x) ^ (2 - 1) * -1) * (2 * (x * (1 - x))) -
        n * (κ - x) ^ 2 * (2 * (1 * (1 - x) + x * -1))) / (2 * (x * (1 - x))) ^ 2) =
        n * (κ - x) * (x + κ - 2 * κ * x) / (2 * (x * (1 - x)) ^ 2) := by
      field_simp
      ring
    rw [e₁]
    field_simp
    ring
  -- the sign of the derivative
  have hsign (x : ℝ) (hx : x ∈ Ioc 0 κ) : dL x = (n * (κ - x) ^ 2 * (1 - 2 * x) +
      2 * (x * (1 - x)) ^ 2 * (1 - 2 * κ) / (x + κ - 2 * κ * x) - (3 - 4 * x) * (x * (1 - x))) /
        (2 * (x * (1 - x)) ^ 2) := by
    have hx01 := h01 x hx
    have a₁ := hx01.1.ne'
    have a₂ := (sub_pos.mpr hx01.2).ne'
    have a₄ := (he x hx).ne'
    simp only [dL]
    have e₁ : n * (κ - x) * (x + κ - 2 * κ * x) / (2 * (x * (1 - x)) ^ 2) -
        n * (κ - x) / (x * (1 - x)) = n * (κ - x) ^ 2 * (1 - 2 * x) / (2 * (x * (1 - x)) ^ 2) := by
      field_simp
      ring
    have e₂ : (1 - 2 * κ) / (x + κ - 2 * κ * x) = 2 * (x * (1 - x)) ^ 2 * (1 - 2 * κ) /
        (x + κ - 2 * κ * x) / (2 * (x * (1 - x)) ^ 2) := by
      field_simp
    have e₃ : (3 - 4 * x) * (x * (1 - x)) / (2 * (x * (1 - x)) ^ 2) =
        3 / 2 * (1 / x) - 1 / 2 * (1 / (1 - x)) := by
      field_simp
      ring
    rw [sub_div (_ + _), add_div (_ * _), ← e₂, ← e₁, e₃]
    ring
  have right_neg (x : ℝ) (hx : x ∈ Ioc 0 κ) (hx2 : 1 / 2 ≤ x) : dL x ≤ 0 := by
    have hx01 := h01 x hx
    have hv := mul_pos hx01.1 (sub_pos.mpr hx01.2)
    have hE := he x hx
    rw [hsign x hx]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have h₁ : n * (κ - x) ^ 2 * (1 - 2 * x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h₂ : 2 * (x * (1 - x)) ^ 2 * (1 - 2 * κ) / (x + κ - 2 * κ * x) ≤
        (3 - 4 * x) * (x * (1 - x)) := by
      rw [div_le_iff₀ hE]
      have h₃ : 0 ≤ (3 - 4 * x) * (x + κ - 2 * κ * x) + 2 * (x * (1 - x)) * (2 * κ - 1) := by
        have hκx := hx.2
        rcases le_total x (3 / 4) with h | h
        · exact add_nonneg (mul_nonneg (by linarith) hE.le)
            (mul_nonneg (by linarith) (by linarith))
        · linarith only [mul_nonneg (show 0 ≤ 4 * x - 3 by linarith)
            (mul_nonneg (sub_nonneg.mpr hκx) (show 0 ≤ 2 * x - 1 by linarith)), mul_nonneg hv.le
            (show 0 ≤ 2 * κ - 4 * x + 2 by linarith)]
      linarith only [mul_nonneg hv.le h₃]
    linarith
  have left_sign (x : ℝ) (hx : x ∈ Ioo 0 κ) (hx2 : x < 1 / 2) : dL x = (1 - 2 * x) *
      (n * (κ - x) ^ 2 - (2 * (x * (1 - x)) + 2 * κ * (x * (1 - x)) / (1 - 2 * x) +
        (1 - 2 * κ) * (x * (1 - x)) * (κ - x) / (κ + x - 2 * κ * x))) /
          (2 * (x * (1 - x)) ^ 2) := by
    have hx' := Ioo_subset_Ioc_self hx
    rw [hsign x hx']
    congr 1
    have a₄ := (he x hx').ne'
    have a₅ : 1 - 2 * x ≠ 0 := by linarith
    rw [add_comm κ x]
    have e₁ : (x + κ - 2 * κ * x) * (x + κ - 2 * κ * x)⁻¹ = 1 := mul_inv_cancel₀ a₄
    have e₂ : (1 - 2 * x) * (2 * κ * (x * (1 - x)) / (1 - 2 * x)) = 2 * κ * (x * (1 - x)) := by
      field_simp
    rw [div_eq_mul_inv _ (x + κ - 2 * κ * x), div_eq_mul_inv _ (x + κ - 2 * κ * x)]
    linear_combination (1 - 2 * κ) * (x * (1 - x)) * e₁ + e₂
  -- quasi-concavity of `L`
  have mono_on (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbκ : b ≤ κ)
      (h : ∀ x ∈ Ioo a b, 0 ≤ dL x) : L a ≤ L b := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x hx ↦
      (hdL x ⟨ha.trans_le hx.1, hx.2.trans hbκ⟩).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioc 0 κ := ⟨ha.trans hx.1, hx.2.le.trans hbκ⟩
    · exact (hdL x hx').differentiableAt.differentiableWithinAt
    · rw [(hdL x hx').deriv]
      exact h x hx
  have anti_on (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbκ : b ≤ κ)
      (h : ∀ x ∈ Ioo a b, dL x ≤ 0) : L b ≤ L a := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun x hx ↦
      (hdL x ⟨ha.trans_le hx.1, hx.2.trans hbκ⟩).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioc 0 κ := ⟨ha.trans hx.1, hx.2.le.trans hbκ⟩
    · exact (hdL x hx').differentiableAt.differentiableWithinAt
    · rw [(hdL x hx').deriv]
      exact h x hx
  have quasi (a s : ℝ) (ha : 0 < a) (has : a ≤ s) (hs : s ≤ κ) : min (L a) (L κ) ≤ L s := by
    rcases hs.eq_or_lt with rfl | hsκ
    · exact min_le_right _ _
    have hs0 : 0 < s := ha.trans_le has
    rcases le_or_gt (1 / 2) s with h | h
    · refine (min_le_right _ _).trans (anti_on s κ hs0 hs le_rfl fun x hx ↦ ?_)
      exact right_neg x ⟨hs0.trans hx.1, hx.2.le⟩ (h.trans hx.1.le)
    let B := fun x ↦ 2 * (x * (1 - x)) + 2 * κ * (x * (1 - x)) / (1 - 2 * x) +
        (1 - 2 * κ) * (x * (1 - x)) * (κ - x) / (κ + x - 2 * κ * x)
    have sgn (x : ℝ) (hx : x ∈ Ioo 0 κ) (hx2 : x < 1 / 2) :
        dL x = (1 - 2 * x) * (n * (κ - x) ^ 2 - B x) / (2 * (x * (1 - x)) ^ 2) :=
      left_sign x hx hx2
    rcases le_total (B s) (n * (κ - s) ^ 2) with hB | hB
    · refine (min_le_left _ _).trans (mono_on a s ha has hs fun x hx ↦ ?_)
      have hx0 := ha.trans hx.1
      rw [sgn x ⟨hx0, hx.2.trans hsκ⟩ (hx.2.trans h)]
      have h₁ : B x ≤ B s := weight_mono hκ1 hx0 hx.2.le hsκ h
      have h₂ : n * (κ - s) ^ 2 ≤ n * (κ - x) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) 2) hn.le
      exact div_nonneg (mul_nonneg (by linarith [hx.2]) (by linarith)) (by positivity)
    · refine (min_le_right _ _).trans (anti_on s κ hs0 hs le_rfl fun x hx ↦ ?_)
      have hx0 := hs0.trans hx.1
      rcases le_or_gt (1 / 2) x with hx2 | hx2
      · exact right_neg x ⟨hx0, hx.2.le⟩ hx2
      rw [sgn x ⟨hx0, hx.2⟩ hx2]
      have h₁ : B s ≤ B x := weight_mono hκ1 hs0 hx.1.le hx.2 hx2
      have h₂ : n * (κ - x) ^ 2 ≤ n * (κ - s) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) 2) hn.le
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
  -- the logarithm of the ratio of the two densities
  set c₀ := log ((√(2 * π))⁻¹ * √n / (2 * (n - k))) with hc₀
  have hlog (x : ℝ) (hx : x ∈ Ioc 0 κ) : log (M x) - log (g x) = c₀ + L x := by
    have hx01 := h01 x hx
    have h₁ := hx01.1
    have h₂ := sub_pos.mpr hx01.2
    have hE := he x hx
    have hb := bmass_pos hkn.le hx01
    have e₁ : zscore n κ x ^ 2 / 2 = n * (κ - x) ^ 2 / (2 * (x * (1 - x))) := by
      rw [zscore, div_pow, sq_sqrt (by positivity)]
      field_simp
    simp only [M, g, L, hc₀]
    rw [e₁]
    simp (disch := positivity) only [log_mul, log_div, log_exp, log_inv, log_sqrt]
    ring
  have hκin : κ ∈ Ioc 0 κ := ⟨hκ0, le_rfl⟩
  have hκκ : 0 ≤ c₀ + L κ := by
    rw [← hlog κ hκin, sub_nonneg]
    apply log_le_log (hg κ hκin)
    have hv := mul_pos hκ0 (sub_pos.mpr hκ1)
    have hr : 0 < √(n * (κ * (1 - κ))) := sqrt_pos.mpr (mul_pos hn hv)
    have hπ : 0 < √(2 * π) := by positivity
    have a₁ := (sub_pos.mpr hκ1).ne'
    have a₂ := hκ0.ne'
    have e₁ : g κ = n * bmass n k κ := by
      simp only [g, hk']
      field_simp
    have e₂ : M κ = n / (√(2 * π) * √(n * (κ * (1 - κ)))) := by
      simp only [M, zscore, sub_self, mul_zero, zero_div]
      rw [show -((0 : ℝ) ^ 2 / 2) = 0 by norm_num, exp_zero, mul_one,
        show κ + κ - 2 * κ * κ = 2 * (κ * (1 - κ)) by ring]
      field_simp
    rw [e₁, e₂, le_div_iff₀ (mul_pos hπ hr)]
    nlinarith only [hb]
  by_cases hc : 0 ≤ c₀ + L p
  · right
    apply monotoneOn_of_deriv_nonneg (f := S) (convex_Icc p p₁) (fun x hx ↦
      (dS x ⟨hp.1.trans_le hx.1, hx.2.trans hp₁⟩).continuousAt.continuousWithinAt) _ _
      (left_mem_Icc.mpr hpp) (right_mem_Icc.mpr hpp) hpp
    all_goals
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioc 0 κ := ⟨hp.1.trans hx.1, hx.2.le.trans hp₁⟩
    · exact (dS x hx').differentiableAt.differentiableWithinAt
    · rw [(dS x hx').deriv, sub_nonneg, ← log_le_log_iff (hg x hx') (hM x hx'), ← sub_nonneg,
        hlog x hx']
      have := quasi p x hp.1 hx.1.le hx'.2
      rcases min_le_iff.mp this with h | h <;> linarith
  · left
    push Not at hc
    have hanti (y : ℝ) (hy : y ∈ Ioo 0 p) : S p ≤ 1 - cdf (gaussianReal 0 1) (zscore n κ y) := by
      have hle : S p ≤ S y := by
        apply antitoneOn_of_deriv_nonpos (f := S) (convex_Icc y p) (fun x hx ↦
          (dS x ⟨hy.1.trans_le hx.1, hx.2.trans hp.2.le⟩).continuousAt.continuousWithinAt) _ _
          (left_mem_Icc.mpr hy.2.le) (right_mem_Icc.mpr hy.2.le) hy.2.le
        all_goals
          intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Ioc 0 κ := ⟨hy.1.trans hx.1, hx.2.le.trans hp.2.le⟩
        · exact (dS x hx').differentiableAt.differentiableWithinAt
        · rw [(dS x hx').deriv, sub_nonpos, ← log_le_log_iff (hM x hx') (hg x hx'), ← sub_nonpos,
            hlog x hx']
          have := quasi x p hx'.1 hx.2.le hp.2.le
          rcases min_le_iff.mp this with h | h <;> linarith
      refine hle.trans ?_
      have : 0 ≤ binomTail n (k + 1) y := by
        have h := monotoneOn_binomTail n (k + 1) (left_mem_Icc.mpr zero_le_one)
          (show y ∈ Icc (0 : ℝ) 1 from ⟨hy.1.le, (hy.2.trans hp.2).le.trans hκ1.le⟩) hy.1.le
        rwa [binomTail_zero_right (by omega)] at h
      simp only [S]
      linarith
    have lim : Tendsto (fun y ↦ 1 - cdf (gaussianReal 0 1) (zscore n κ y)) (𝓝[>] 0) (𝓝 0) := by
      have tid : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have l₁ : Tendsto (fun y : ℝ ↦ √(n * (y * (1 - y)))) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have h := ((tid.mul (tid.const_sub 1)).const_mul (n : ℝ)).sqrt
          simpa using h
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
          exact sqrt_pos.mpr (mul_pos hn (mul_pos hy.1 (sub_pos.mpr hy.2)))
      have l₂ : Tendsto (fun y : ℝ ↦ n * (κ - y)) (𝓝[>] 0) (𝓝 (n * κ)) := by
        have h := (tid.const_sub κ).const_mul (n : ℝ)
        rwa [sub_zero] at h
      have l₃ := Filter.Tendsto.pos_mul_atTop (mul_pos hn hκ0) l₂
        (tendsto_inv_nhdsGT_zero.comp l₁)
      have h := ((tendsto_cdf_atTop (gaussianReal 0 1)).comp l₃).const_sub 1
      rw [sub_self] at h
      refine h.congr fun y ↦ ?_
      simp only [Function.comp_apply, zscore, div_eq_mul_inv]
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT hp.1] with y hy using hanti y hy

/-- For `0 < k < n` and `0 < p < κ = k / n`, assuming the scaled central mass is at most one, the
one-sided error at `p` is nonpositive or at most that at `κ`. -/
lemma left_dichotomy {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ : ℝ} (hκ : κ = (k : ℝ) / n)
    (hb : √(2 * π) * √(n * (κ * (1 - κ))) * bmass n k κ ≤ 1) {p : ℝ} (hp : p ∈ Ioo 0 κ) :
    1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p) ≤ 0 ∨
      1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) (zscore n κ p) ≤
        1 - binomTail n (k + 1) κ - 1 / 2 := by
  have h := left_dichotomy_aux hk hkn hκ hb hp hp.2.le le_rfl
  have h0 : zscore n κ κ = 0 := by simp [zscore]
  rwa [h0, cdf_gaussianReal_zero] at h

/-! ### Elementary facts -/

/-- The number `√(2π)` is positive. -/
lemma sqrt_two_pi_pos : 0 < √(2 * π) := by positivity

/-- A rational upper bound for `√(2π)`. -/
lemma sqrt_two_pi_le : √(2 * π) ≤ 25067 / 10000 := by
  apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  have := Real.pi_lt_d4
  norm_num
  linarith

/-- For `k ≤ n`, exchanging successes and failures turns the upper tail at `k + 1` into the
complement of the upper tail at `n - k`. -/
lemma binomTail_symm {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    binomTail n (k + 1) p = 1 - binomTail n (n - k) (1 - p) := by
  have h₁ : binomTail n (n - k) (1 - p) =
      ∑ i ∈ Finset.Icc 0 k, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    rw [binomTail]
    refine Finset.sum_nbij' (fun i ↦ n - i) (fun i ↦ n - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Nat.choose_symm hi.2, sub_sub_cancel, Nat.sub_sub_self hi.2]
      ring
  have h₂ := binomTail_zero n p
  have h₃ : Finset.Icc 0 n = Finset.Icc 0 k ∪ Finset.Icc (k + 1) n := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h₄ : Disjoint (Finset.Icc 0 k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]; intro i; simp only [Finset.mem_Icc]; omega
  rw [binomTail, h₃, Finset.sum_union h₄] at h₂
  rw [h₁, binomTail]
  linarith

end BerryEsseenWanted.SchulzBernoulliOptimum.Internal
