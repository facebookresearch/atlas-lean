/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import MathlibExt.NumberTheory.BalLogarithmicIntegralSum
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight.Iterative
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightIsGreatestPrimeIndexHeightLevel
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightSumHeightAsymptotic
public import MathlibExt.NumberTheory.CompletelyAdditiveHeight.ProfileSimplePole
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightMatulaMin
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightMatulaIsGreatestLevel
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightCanonicalSeqAverageOrder
public import MathlibExt.NumberTheory.CompletelyAdditiveHeightCanonicalSeqPlanePartitionProfileGrowth

import MathlibExt.NumberTheory.RaikovTauberian
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Identifying a height profile

`MetaMathlibExt.heightProfile_identification` recovers the prime profile from level growth.

The pole gives a power law for the cumulative prime count. Integrating that count against
an exponential kernel and expanding the logarithm of the Euler product gives the leading
term of the log partition function. A single level bounds this function from below.
Weighted AM–GM bounds it from above, with matching constants in the limit.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Asymptotics MeasureTheory Set Topology

-- The substitution s ↦ r s moves the pole to one and divides its residue by r.
private lemma cumulative_limit {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {r A : ℝ} (hr : 0 < r)
    {G : ℂ → ℂ} (hM : MeinardusHypotheses a r A G) :
    Tendsto (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) / x ^ r) atTop (𝓝 (A / r)) := by
  obtain ⟨d, hd, _, hL, ⟨R, hR, hG⟩, _⟩ := hM
  let U := {s : ℂ | 0 < s.re}
  let H (s : ℂ) := ((A / r : ℝ) : ℂ) + (s - 1) * R (r * s)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUre : {s : ℂ | 1 ≤ s.re} ⊆ U := fun s hs => zero_lt_one.trans_le (show 1 ≤ s.re from hs)
  have hH : DifferentiableOn ℂ H U := by
    apply DifferentiableOn.add (differentiableOn_const _)
    refine (differentiableOn_id.sub (differentiableOn_const _)).mul
      (hR.comp (f := fun s => (r : ℂ) * s) (by fun_prop) ?_)
    intro s hs
    change -d ≤ ((r : ℂ) * s).re
    simpa using (neg_nonpos.mpr hd.le).trans (mul_nonneg hr.le (show 0 < s.re from hs).le)
  have hconv := fun s hs => (hL s hs).1
  have hF (s : ℂ) (hs : 1 < s.re) :
      LSeries (fun n => (a n : ℂ)) ((r : ℂ) * s) = H s / (s - 1) ^ ((1 : ℝ) : ℂ) := by
    have ht : r < ((r : ℂ) * s).re := by simp; nlinarith
    have hne : (r : ℂ) * s ≠ r := fun h => by simp [h] at ht
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
    rw [(hL _ ht).2, hG _ (by linarith) hne]
    simp only [H, Complex.ofReal_div, Complex.ofReal_one, Complex.cpow_one]
    rw [← mul_sub_one]
    field_simp
  have hlim := Raikov.tendsto_logSum hr ha (β := 1) zero_lt_one hU hUre hH hconv hF
    (c := A / r) (by simp [H])
  apply (hlim.comp (Real.tendsto_log_atTop.const_mul_atTop hr)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx' := zero_lt_one.trans hx
  have htime : r * Real.log x / r = Real.log x := by field_simp
  change Real.exp (-(r * Real.log x)) * Raikov.logSum r a (r * Real.log x) /
    (r * Real.log x) ^ ((1 : ℝ) - 1) = (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) / x ^ r
  rw [sub_self, Real.rpow_zero, div_one, Raikov.logSum, htime, Real.exp_log hx', Real.exp_neg,
    Real.rpow_def_of_pos hx', mul_comm (Real.log x) r, div_eq_mul_inv, mul_comm]

/-! ### Exponential averages of the prime profile -/

private noncomputable def cum (a : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k

private lemma cum_mono {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : Monotone (cum a) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono h)) (fun k _ _ => ha k)

private noncomputable def transform (a : ℕ → ℝ) (x : ℝ) :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * cum a (t * x)

-- A prime of height k enters the cumulative sum when t ≥ k / x. Its contribution
-- to the integral is therefore exp (-k / x).
private lemma transform_data {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha₀ : a 0 = 0)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hl : Tendsto (fun x => cum a x / x ^ r) atTop (𝓝 c)) :
    (∀ x : ℝ, 0 < x → HasSum (fun k : ℕ => a k * Real.exp (-(k : ℝ) / x)) (transform a x)) ∧
    (∃ B : ℝ, ∀ x : ℝ, 0 < x → ‖transform a x / x ^ r‖ ≤ B) ∧
    Tendsto (fun x => transform a x / x ^ r) atTop (𝓝 (Real.Gamma (r + 1) * c)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hl.eventually_le_const (lt_add_one c))
  let C := c + 1 + cum a X
  have hn (x) : 0 ≤ cum a x := Finset.sum_nonneg fun k _ => ha k
  have hC : 0 ≤ C := add_nonneg (by positivity) (hn _)
  have hb (x : ℝ) (hx : 0 < x) : cum a x / x ^ r ≤ C := by
    rcases le_total X x with h | h
    · exact (hX x h).trans (le_add_of_nonneg_right (hn X))
    by_cases h1 : 1 ≤ x
    · exact (div_le_self (hn x) (Real.one_le_rpow h1 hr.le)).trans
        (((cum_mono ha) h).trans (le_add_of_nonneg_left (by positivity)))
    simp [cum, Nat.floor_eq_zero.mpr (lt_of_not_ge h1), hC]
  let F (x t : ℝ) := Real.exp (-t) * cum a (t * x)
  have hm (x) : Measurable (F x) :=
    (Real.measurable_exp.comp measurable_neg).mul
      ((cum_mono ha).measurable.comp (measurable_id.mul_const x))
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ r) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (show 0 < r + 1 by positivity)
  have he (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
      F x t / x ^ r = Real.exp (-t) * t ^ r * (cum a (t * x) / (t * x) ^ r) := by
    rw [Real.mul_rpow ht.le hx.le]
    unfold F
    field_simp
  have hdom (x : ℝ) (hx : 0 < x) : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F x t / x ^ r‖ ≤ Real.exp (-t) * t ^ r * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [he x t hx ht, Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
      (div_nonneg (hn _) (Real.rpow_nonneg (mul_nonneg ht.le hx.le) _)))]
    exact mul_le_mul_of_nonneg_left (hb _ (mul_pos ht hx))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  have hi' (x : ℝ) (hx : 0 < x) : IntegrableOn (F x) (Ioi 0) := by
    have h := (hi.mul_const C).mono' ((hm x).div_const _).aestronglyMeasurable (hdom x hx)
    simpa only [IntegrableOn, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx r).ne'] using
      h.mul_const (x ^ r)
  refine ⟨fun x hx => ?_, ⟨∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ r * C, fun x hx => ?_⟩, ?_⟩
  · let D (k : ℕ) := (Ici ((k : ℝ) / x)).indicator (fun t => a k * Real.exp (-t))
    have hd (t : ℝ) (ht : 0 < t) : HasSum (fun k => D k t) (F x t) := by
      rw [show F x t = ∑ k ∈ Finset.Icc 1 ⌊t * x⌋₊, D k t by
        unfold F cum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have h := (Nat.le_floor_iff (mul_pos ht hx).le).mp (Finset.mem_Icc.mp hk).2
        rw [show D k t = _ from indicator_of_mem (show t ∈ Ici ((k : ℝ) / x) from
          (div_le_iff₀ hx).mpr h) (fun t => a k * Real.exp (-t)), mul_comm]]
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      by_cases h : k = 0
      · simp [D, h, ha₀]
      exact indicator_of_notMem (fun htk => hk (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,
        Nat.le_floor ((div_le_iff₀ hx).mp htk)⟩)) _
    have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun k => D k t) (F x t) :=
      (ae_restrict_mem measurableSet_Ioi).mono hd
    have hs := hasSum_integral_of_dominated_convergence (F := D) D
      (fun k => (show Measurable (D k) from
        (measurable_const.mul (Real.measurable_exp.comp measurable_neg)).indicator
          measurableSet_Ici).aestronglyMeasurable)
      (fun k => ae_of_all _ fun t => (Real.norm_of_nonneg (indicator_nonneg
        (fun _ _ => mul_nonneg (ha k) (Real.exp_pos _).le) t)).le)
      (hae.mono fun _ h => h.summable) ((hi' x hx).congr (hae.mono fun _ h => h.tsum_eq.symm)) hae
    refine hs.congr_fun fun k => ?_
    unfold D
    rw [setIntegral_indicator measurableSet_Ici, integral_const_mul]
    by_cases hk : k = 0
    · simp [hk, ha₀]
    have hkx : 0 < (k : ℝ) / x := by positivity
    rw [inter_eq_right.mpr (Ici_subset_Ioi.mpr hkx), integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi, neg_div]
  · unfold transform
    rw [← integral_div]
    exact norm_integral_le_of_norm_le (hi.mul_const C) (hdom x hx)
  · have hg := Real.Gamma_eq_integral (show 0 < r + 1 by positivity)
    rw [add_sub_cancel_right] at hg
    simp only [transform, ← integral_div, hg, ← integral_mul_const]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => Real.exp (-t) * t ^ r * C)
    · exact Eventually.of_forall fun x => ((hm x).div_const _).aestronglyMeasurable
    · exact (eventually_gt_atTop 0).mono hdom
    · exact hi.mul_const C
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply ((hl.comp (tendsto_id.const_mul_atTop (show 0 < t from ht))).const_mul
      (Real.exp (-t) * t ^ r)).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (he x t hx ht).symm

private lemma regroup {P : ℕ → Prop} {H : ℕ → ℕ}
    (hf : ∀ n, {m | P m ∧ H m = n}.Finite) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {S : ℝ} (hs : HasSum (fun n => (Nat.card {m // P m ∧ H m = n} : ℝ) * w n) S) :
    HasSum (fun m : {m // P m} => w (H m)) S := by
  classical
  let e : (Σ n, {m // P m ∧ H m = n}) ≃ {m // P m} :=
    ⟨fun p => ⟨p.2.1, p.2.2.1⟩, fun m => ⟨H m, m, m.2, rfl⟩,
      by rintro ⟨n, m, hm, rfl⟩; rfl, fun m => rfl⟩
  let f := (fun m : {m // P m} => w (H m)) ∘ e
  have h (n) : HasSum (fun m => f ⟨n, m⟩)
      ((Nat.card {m // P m ∧ H m = n} : ℝ) * w n) := by
    let : Fintype {m // P m ∧ H m = n} := (hf n).fintype
    rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul]
    simpa using (hasSum_fintype (fun _ : {m // P m ∧ H m = n} => w n)).congr_fun
      (g := fun m => f ⟨n, m⟩) (fun m => congrArg w m.2.2)
  apply e.hasSum_iff.mp
  apply hs.sigma_of_hasSum h
  rw [summable_sigma_of_nonneg (f := f) (fun p => hw _)]
  refine ⟨fun n => (h n).summable, hs.summable.congr fun n => (h n).tsum_eq.symm⟩

private lemma zeta_data {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (r + 1)) (riemannZeta (r + 1)).re ∧
      0 < (riemannZeta (r + 1)).re := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (r + 1)) := by
    have hab (n : ℕ) : |(n : ℝ) + 1| = n + (1 : ℝ) := abs_of_pos (by positivity)
    simpa only [hab] using
      (Real.summable_one_div_nat_add_rpow 1 (r + 1)).mpr (by linarith)
  have he : riemannZeta (r + 1) =
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (r + 1) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hr), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [he, Complex.ofReal_re]
  exact ⟨hs.hasSum, hs.tsum_pos (fun n => by positivity) 0 (by positivity)⟩

private noncomputable def logSeries (a : ℕ → ℝ) (x : ℝ) :=
  ∑' n : ℕ, transform a (x / (n + 1)) / (n + 1)

private lemma logSeries_data {a : ℕ → ℝ} {r c : ℝ} (hr : 0 < r)
    (hb : ∃ B : ℝ, ∀ x : ℝ, 0 < x → ‖transform a x / x ^ r‖ ≤ B)
    (hl : Tendsto (fun x => transform a x / x ^ r) atTop (𝓝 c)) :
    (∀ x : ℝ, 0 < x → Summable (fun n : ℕ => transform a (x / (n + 1)) / (n + 1))) ∧
    Tendsto (fun x => logSeries a x / x ^ r) atTop (𝓝 (c * (riemannZeta (r + 1)).re)) := by
  obtain ⟨B, hB⟩ := hb
  let w (n : ℕ) := 1 / ((n : ℝ) + 1) ^ (r + 1)
  let F (x : ℝ) (n : ℕ) := transform a (x / (n + 1)) / (n + 1) / x ^ r
  have he (x : ℝ) (hx : 0 < x) (n : ℕ) : F x n =
      transform a (x / (n + 1)) / (x / (n + 1)) ^ r * w n := by
    unfold F w
    rw [Real.div_rpow hx.le (by positivity), Real.rpow_add_one (by positivity)]
    field_simp
  have hd (x : ℝ) (hx : 0 < x) (n : ℕ) : ‖F x n‖ ≤ B * w n := by
    rw [he _ hx, norm_mul, Real.norm_of_nonneg (show 0 ≤ w n by unfold w; positivity)]
    exact mul_le_mul_of_nonneg_right (hB _ (by positivity)) (by unfold w; positivity)
  have hw : HasSum w _ := (zeta_data hr).1
  constructor
  · intro x hx
    have h := (hw.summable.mul_left B).of_norm_bounded (hd x hx)
    simpa only [F, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx r).ne'] using h.mul_right (x ^ r)
  · have ht (n : ℕ) : Tendsto (fun x => F x n) atTop (𝓝 (c * w n)) := by
      apply ((hl.comp (tendsto_id.atTop_div_const
        (show 0 < (n : ℝ) + 1 by positivity))).mul_const (w n)).congr'
      exact (eventually_gt_atTop 0).mono fun x hx => (he x hx n).symm
    rw [← (hw.mul_left c).tsum_eq]
    simp only [logSeries, ← tsum_div_const]
    exact tendsto_tsum_of_dominated_convergence (hw.summable.mul_left B) ht
      ((eventually_gt_atTop 0).mono hd)

/-! ### Euler product over the primes grouped by height -/

private noncomputable def weights (H : ℕ → ℕ) (n : ℕ) : ℝ :=
  {p : ℕ | p.Prime ∧ H p = n}.ncard

private noncomputable def levels (H : ℕ → ℕ) (n : ℕ) : ℝ :=
  Nat.card {m : ℕ // 0 < m ∧ H m = n}

private lemma primes_finite {H : ℕ → ℕ} (h : IsHeightFunction H) (n : ℕ) :
    {p : ℕ | p.Prime ∧ H p = n}.Finite := by
  rcases n with _ | n
  · refine finite_empty.subset ?_
    rintro p ⟨hp, he⟩
    have := h.prime_pos p hp
    omega
  exact h.finite_primes _ n.succ_pos

private lemma levels_finite {H : ℕ → ℕ} (h : IsHeightFunction H) (n : ℕ) :
    {m : ℕ | 0 < m ∧ H m = n}.Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfin := (finite_Icc 1 n).biUnion fun k hk =>
      ((primes_finite h k).prod (ih (n - k) (by have := hk.1; have := hk.2; omega))).image
        (fun p => p.1 * p.2)
    refine ((finite_singleton 1).union hfin).subset ?_
    rintro m ⟨hm, he⟩
    by_cases h1 : m = 1
    · exact Or.inl h1
    obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hq := Nat.pos_of_mul_pos_left hm
    rw [h.additive _ _ hp.pos hq] at he
    exact Or.inr (mem_iUnion₂.mpr
      ⟨H p, ⟨h.prime_pos p hp, by omega⟩, (p, q), ⟨⟨hp, rfl⟩, hq,
        by change H q = n - H p; omega⟩, rfl⟩)

private lemma log_prime_sum {H : ℕ → ℕ} (h : IsHeightFunction H)
    (hs : ∀ y : ℝ, 0 < y → HasSum (fun k : ℕ => weights H k * Real.exp (-(k : ℝ) / y))
      (transform (weights H) y)) {x : ℝ} (hx : 0 < x)
    (ht : Summable (fun n : ℕ => transform (weights H) (x / (n + 1)) / (n + 1))) :
    HasSum (fun p : Nat.Primes => -Real.log (1 - Real.exp (-(H p : ℝ) / x)))
      (logSeries (weights H) x) := by
  let f (n : ℕ) (p : Nat.Primes) := Real.exp (-(H p : ℝ) / x) ^ (n + 1) / (n + 1)
  have hrow (n : ℕ) : HasSum (f n) (transform (weights H) (x / (n + 1)) / (n + 1)) := by
    have ht' := hs (x / (n + 1)) (by positivity)
    simp only [weights, Set.ncard_ofPred] at ht'
    have hu := regroup (primes_finite h) (w := fun k => Real.exp (-(k : ℝ) / (x / (n + 1))))
      (fun k => (Real.exp_pos _).le) ht'
    refine (hu.div_const (n + 1 : ℝ)).congr_fun fun p => ?_
    unfold f
    rw [← Real.exp_nat_mul]
    push_cast
    congr 2
    rw [div_div_eq_mul_div]
    ring
  have hcol (p : Nat.Primes) : HasSum (fun n => f n p)
      (-Real.log (1 - Real.exp (-(H p : ℝ) / x))) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have hpos : 0 < H p := h.prime_pos p p.prop
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hpos)) hx
  have hsum : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry f)
      (fun p => by simp only [Function.uncurry, f]; positivity)).mpr
    exact ⟨fun n => (hrow n).summable, ht.congr fun n => (hrow n).tsum_eq.symm⟩
  have he := hsum.hasSum.prod_fiberwise hrow
  have he' := hsum.prod_symm.hasSum.prod_fiberwise hcol
  unfold logSeries
  rw [he.tsum_eq, ← (Equiv.prodComm Nat.Primes ℕ).tsum_eq (Function.uncurry f)]
  exact he'

private lemma log_partition {H : ℕ → ℕ} (h : IsHeightFunction H) {x : ℝ} (hx : 0 < x)
    (hs : HasSum (fun p : Nat.Primes => -Real.log (1 - Real.exp (-(H p : ℝ) / x)))
      (logSeries (weights H) x))
    (ht : Summable (fun n : ℕ => levels H n * Real.exp (-(n : ℝ) / x))) :
    Real.log (∑' n : ℕ, levels H n * Real.exp (-(n : ℝ) / x)) = logSeries (weights H) x := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun m => if 0 < m then Real.exp (-(H m : ℝ) / x) else 0
      map_zero' := by simp
      map_one' := by simp [h.additive.map_one]
      map_mul' := by
        intro m n
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        simp [hm, hn, Nat.mul_pos hm hn, h.additive m n hm hn, add_div, Real.exp_add, mul_comm] }
  have hf (m : ℕ) (hm : 0 < m) : f m = Real.exp (-(H m : ℝ) / x) := ite_eq_left hm
  have hsum : HasSum f (∑' n : ℕ, levels H n * Real.exp (-(n : ℝ) / x)) := by
    apply (hasSum_subtype_iff_of_support_subset (s := {m : ℕ | 0 < m}) (f := f)
      (fun m hm => Nat.pos_of_ne_zero (fun he => hm (by rw [he, map_zero])))).mp
    exact (regroup (levels_finite h) (w := fun k => Real.exp (-(k : ℝ) / x))
      (fun _ => (Real.exp_pos _).le) ht.hasSum).congr_fun fun m => hf m m.2
  have hp := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f)
    hsum.summable.norm
  rw [hsum.tsum_eq] at hp
  have he : HasProd (fun p : Nat.Primes => (1 - f p)⁻¹)
      (Real.exp (logSeries (weights H) x)) := by
    apply Real.hasProd_of_hasSum_log
    · intro p
      rw [hf p p.prop.pos, inv_pos, sub_pos, Real.exp_lt_one_iff]
      have hpos : 0 < H p := h.prime_pos p p.prop
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hpos)) hx
    exact hs.congr_fun fun p => by rw [hf p p.prop.pos, Real.log_inv]
  rw [hp.unique he, Real.log_exp]

/-! ### Bounds from level growth -/

private lemma level_log {N : ℕ → ℝ} {b C κ β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (h : N ~[atTop] fun n : ℕ => b * (n : ℝ) ^ κ * Real.exp (C * (n : ℝ) ^ β)) :
    (∀ᶠ n in atTop, 0 < N n) ∧
    Tendsto (fun n : ℕ => Real.log (N n) / (n : ℝ) ^ β) atTop (𝓝 C) := by
  let v (n : ℕ) := b * (n : ℝ) ^ κ * Real.exp (C * (n : ℝ) ^ β)
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold v
    positivity
  have hn := h.eventually_pos hv
  refine ⟨hn, ?_⟩
  have ht := (isEquivalent_iff_tendsto_one (hv.mono fun _ hx => hx.ne')).mp h
  have hl := ht.log one_ne_zero
  have hp := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (((hl.add_const (Real.log b)).div_atTop hp).add
    (hlog.const_mul κ)).add_const C
  rw [mul_zero, zero_add, zero_add] at he
  apply he.congr'
  filter_upwards [hn, hv, eventually_gt_atTop 0] with n hN hvn hn'
  change (Real.log (N n / v n) + Real.log b) / (n : ℝ) ^ β +
    κ * (Real.log n / (n : ℝ) ^ β) + C = _
  rw [Real.log_div hN.ne' hvn.ne']
  unfold v
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul hb.ne' (by positivity), Real.log_rpow (by positivity)]
  field_simp
  ring

private lemma damped_levels {N : ℕ → ℝ} {C β D : ℝ} (hβ : 0 < β)
    (hn : ∀ᶠ n in atTop, 0 < N n)
    (hl : Tendsto (fun n : ℕ => Real.log (N n) / (n : ℝ) ^ β) atTop (𝓝 C))
    (hd : C < D) :
    Summable (fun n : ℕ => N n * Real.exp (-D * (n : ℝ) ^ β)) := by
  have hlog := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (hl.add (hlog.const_mul 2)).eventually_le_const (show C + 2 * 0 < D by simpa)
  apply (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 2 by norm_num)
    ).of_norm_bounded_eventually_nat
  filter_upwards [ht, hn, eventually_gt_atTop 0] with n ht' hn' hn₀
  change Real.log (N n) / (n : ℝ) ^ β + 2 * (Real.log n / (n : ℝ) ^ β) ≤ D at ht'
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)] at ht'
  rw [Real.norm_of_nonneg (by positivity), ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hn'.ne' (by positivity), Real.log_exp, Real.log_div one_ne_zero (by positivity),
    Real.log_one, Real.log_rpow (by positivity)]
  linarith

private noncomputable def scale (β D : ℝ) (n : ℕ) := (n : ℝ) ^ (1 - β) / (D * β)

-- For D above the growth constant the damped weights are summable. At the chosen
-- scale the remaining exponential is maximal at k = n, by weighted AM–GM.
private lemma saddle_bound {N : ℕ → ℝ} (hn : ∀ n, 0 ≤ N n)
    {β D : ℝ} (hb : 0 < β) (hb' : β < 1) (hd : 0 < D)
    (hs : Summable (fun n : ℕ => N n * Real.exp (-D * (n : ℝ) ^ β)))
    {n : ℕ} (hn' : 0 < n) :
    Summable (fun k : ℕ => N k * Real.exp (-(k : ℝ) / scale β D n)) ∧
    (∑' k : ℕ, N k * Real.exp (-(k : ℝ) / scale β D n)) ≤
      (∑' k : ℕ, N k * Real.exp (-D * (k : ℝ) ^ β)) *
        Real.exp (D * (1 - β) * (n : ℝ) ^ β) := by
  have he : (n : ℝ) ^ β * (n : ℝ) ^ (1 - β) = n := by
    rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
  have h (k : ℕ) : N k * Real.exp (-(k : ℝ) / scale β D n) ≤
      N k * Real.exp (-D * (k : ℝ) ^ β) * Real.exp (D * (1 - β) * (n : ℝ) ^ β) := by
    have hu := Real.geom_mean_le_arith_mean2_weighted hb.le (sub_nonneg.mpr hb'.le)
      (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg n) (by ring)
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (hn k)
    rw [Real.exp_le_exp, scale, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linear_combination D * hu - D * (1 - β) * he
  have hs' := hs.mul_right (Real.exp (D * (1 - β) * (n : ℝ) ^ β))
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (hn k) (Real.exp_pos _).le) h hs'
  exact ⟨ht, (ht.tsum_le_tsum h hs').trans_eq (tsum_mul_right)⟩

private lemma saddle_comparison {N : ℕ → ℝ} (hn : ∀ n, 0 ≤ N n)
    {β C r K : ℝ} (hb : 0 < β) (hb' : β < 1) (hc : 0 < C)
    (hpos : ∀ᶠ n in atTop, 0 < N n)
    (hl : Tendsto (fun n : ℕ => Real.log (N n) / (n : ℝ) ^ β) atTop (𝓝 C))
    {Z : ℝ → ℝ} (hz : Tendsto (fun x => Z x / x ^ r) atTop (𝓝 K))
    (he : ∀ x : ℝ, 0 < x → Summable (fun k : ℕ => N k * Real.exp (-(k : ℝ) / x)) →
      Real.log (∑' k : ℕ, N k * Real.exp (-(k : ℝ) / x)) = Z x)
    {D : ℝ} (hd : C < D) :
    ∃ L F U : ℕ → ℝ,
      Tendsto (fun n => L n / (n : ℝ) ^ β) atTop (𝓝 (C - D * β)) ∧
      Tendsto (fun n => F n / (n : ℝ) ^ ((1 - β) * r)) atTop (𝓝 (K / (D * β) ^ r)) ∧
      Tendsto (fun n => U n / (n : ℝ) ^ β) atTop (𝓝 (D * (1 - β))) ∧
      ∀ᶠ n in atTop, L n ≤ F n ∧ F n ≤ U n := by
  have hd' := hc.trans hd
  have hs := damped_levels hb hpos hl hd
  let S := ∑' k : ℕ, N k * Real.exp (-D * (k : ℝ) ^ β)
  obtain ⟨m, hm⟩ := hpos.exists
  have hS : 0 < S := hs.tsum_pos (fun k => mul_nonneg (hn k) (Real.exp_pos _).le) m
    (mul_pos hm (Real.exp_pos _))
  refine ⟨fun n => Real.log (N n) - D * β * (n : ℝ) ^ β, fun n => Z (scale β D n),
    fun n => Real.log S + D * (1 - β) * (n : ℝ) ^ β, ?_, ?_, ?_, ?_⟩
  · apply (hl.sub_const (D * β)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity)]
  · have ht : Tendsto (scale β D) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hb')).comp tendsto_natCast_atTop_atTop
        ).atTop_div_const (mul_pos hd' hb)
    apply ((hz.comp ht).div_const ((D * β) ^ r)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply, scale, Real.div_rpow (by positivity : 0 ≤
      (n : ℝ) ^ (1 - β)) (mul_pos hd' hb).le, Real.rpow_mul (Nat.cast_nonneg n)]
    field_simp
  · have ht := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu := ((tendsto_const_nhds (x := Real.log S)).div_atTop ht).add_const (D * (1 - β))
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    rfl
  filter_upwards [hpos, eventually_gt_atTop 0] with n hN hn'
  have hx : 0 < scale β D n := by unfold scale; positivity
  obtain ⟨hs', hu⟩ := saddle_bound hn hb hb' hd' hs hn'
  rw [← he _ hx hs']
  have hlow := hs'.le_tsum n (fun k _ => mul_nonneg (hn k) (Real.exp_pos _).le)
  have hterm := mul_pos hN (Real.exp_pos (-(n : ℝ) / scale β D n))
  constructor
  · have h := Real.log_le_log hterm hlow
    rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    refine le_trans (le_of_eq ?_) h
    rw [scale, Real.rpow_sub (by positivity), Real.rpow_one]
    field_simp
    ring
  · have h := Real.log_le_log (hterm.trans_le hlow) hu
    rwa [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp] at h

private lemma smaller_power {f : ℕ → ℝ} {p q c : ℝ} (hp : p < q)
    (h : Tendsto (fun n => f n / (n : ℝ) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n => f n / (n : ℝ) ^ q) atTop (𝓝 0) := by
  have ht := h.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : 0 < (n : ℝ))]
  field_simp

-- First compare exponents at one fixed D close to C. Then take D down to C
-- to make the lower and upper bounds agree.
private lemma identify_powers {β C r K : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hc : 0 < C) (hr : 0 < r) (hk : 0 < K)
    (h : ∀ D : ℝ, C < D → ∃ L F U : ℕ → ℝ,
      Tendsto (fun n => L n / (n : ℝ) ^ β) atTop (𝓝 (C - D * β)) ∧
      Tendsto (fun n => F n / (n : ℝ) ^ ((1 - β) * r)) atTop (𝓝 (K / (D * β) ^ r)) ∧
      Tendsto (fun n => U n / (n : ℝ) ^ β) atTop (𝓝 (D * (1 - β))) ∧
      ∀ᶠ n in atTop, L n ≤ F n ∧ F n ≤ U n) :
    β = (1 - β) * r ∧ K / (C * β) ^ r = C * (1 - β) := by
  have hD : ∀ᶠ D in 𝓝[>] C, C < D := self_mem_nhdsWithin
  have hsmall : ∀ᶠ D in 𝓝[>] C, D * β < C :=
    ((continuous_id.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (mul_lt_of_lt_one_right hc hb')).filter_mono nhdsWithin_le_nhds
  have he : β = (1 - β) * r := by
    obtain ⟨D, hd, hd'⟩ := (hD.and hsmall).exists
    have hd₀ := hc.trans hd
    obtain ⟨L, F, U, hl, hf, hu, hs⟩ := h D hd
    rcases lt_trichotomy β ((1 - β) * r) with hlt | he | hgt
    · have hle := le_of_tendsto_of_tendsto hf (smaller_power hlt hu)
        (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.2 (by positivity))
      exact False.elim ((not_lt.mpr hle) (by positivity))
    · exact he
    have hle := le_of_tendsto_of_tendsto hl (smaller_power hgt hf)
      (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.1 (by positivity))
    linarith
  refine ⟨he, ?_⟩
  have hid : Tendsto (fun D => D) (𝓝[>] C) (𝓝 C) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have ht := tendsto_const_nhds (x := K) |>.div
    ((hid.mul_const β).rpow_const (p := r) (Or.inr hr.le)) (by positivity)
  have hs : ∀ᶠ D in 𝓝[>] C, C - D * β ≤ K / (D * β) ^ r ∧ K / (D * β) ^ r ≤ D * (1 - β) := by
    filter_upwards [hD] with D hd
    obtain ⟨L, F, U, hl, hf, hu, hs⟩ := h D hd
    rw [← he] at hf
    exact ⟨le_of_tendsto_of_tendsto hl hf
      (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.1 (by positivity)),
      le_of_tendsto_of_tendsto hf hu
      (hs.mono fun _ hx => div_le_div_of_nonneg_right hx.2 (by positivity))⟩
  apply le_antisymm (le_of_tendsto_of_tendsto ht (hid.mul_const _) (hs.mono fun _ h => h.2))
  rw [mul_sub, mul_one]
  exact le_of_tendsto_of_tendsto ((hid.mul_const β).const_sub C) ht (hs.mono fun _ h => h.1)

private lemma recover_constant {β C r A z : ℝ} (hb : 0 < β) (hc : 0 < C) (hr : 0 < r)
    (he : β = (1 - β) * r)
    (hk : Real.Gamma (r + 1) * (A / r) * z / (C * β) ^ r = C * (1 - β)) :
    C = (1 + 1 / r) * (A * Real.Gamma (r + 1) * z) ^ (1 / (r + 1)) := by
  have hpow : A * Real.Gamma (r + 1) * z = (C * β) ^ (r + 1) := by
    rw [Real.rpow_add_one (by positivity)]
    rw [div_eq_iff (by positivity)] at hk
    field_simp at hk
    linear_combination hk - C * (C * β) ^ r * he
  rw [hpow, one_div (r + 1), Real.rpow_rpow_inv (by positivity) (by positivity)]
  field_simp
  linear_combination -he

end Helpers

/-- **Identifying the profile from the growth of the levels.** Let $H$ be a height function, for
$k \ge 0$ let $\pi_k$ be the number of primes $p$ with $H(p) = k$, and for $n \ge 0$ let $N_n$ be
the number of integers $m \ge 1$ with $H(m) = n$. Let $r > 0$ and $A > 0$ be real numbers and
suppose that the weights $(\pi_k)$ satisfy Meinardus' hypotheses with exponent $r$, residue $A$
and some continuation $G$. Suppose further that $N_n \sim C_1 n^{\kappa} \exp(C_2 n^{\beta})$ as
$n \to \infty$ for real numbers $C_1 > 0$, $C_2 > 0$, $\kappa$ and $\beta$ with $0 < \beta < 1$.
Then $\beta = r/(r + 1)$, $r = \beta/(1 - \beta)$,
$C_2 = (1 + 1/r)\bigl(A\,\Gamma(r + 1)\,\zeta(r + 1)\bigr)^{1/(r+1)}$, and
$\sum_{k=1}^{\lfloor x \rfloor} \pi_k \sim (A/r)\, x^r$ as the real number $x$ tends to $\infty$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Corollary 1 (`integers-2026-A116-cor-1`). -/
public theorem heightProfile_identification {H : ℕ → ℕ} (hH : IsHeightFunction H)
    {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {G : ℂ → ℂ}
    (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) r A G)
    {C₁ C₂ κ β : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hN : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
      (fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ β))) :
    β = r / (r + 1) ∧ r = β / (1 - β) ∧
      C₂ = (1 + 1 / r) * (A * Real.Gamma (r + 1) * (riemannZeta (r + 1)).re) ^ (1 / (r + 1)) ∧
      Asymptotics.IsEquivalent atTop
        (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, {p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ))
        (fun x : ℝ => A / r * x ^ r)
    := by
  have hcum : Tendsto (fun x => cum (weights H) x / x ^ r) atTop (nhds (A / r)) :=
    cumulative_limit (a := weights H) (fun _ => Nat.cast_nonneg _) hr hM
  have hz : weights H 0 = 0 := by
    have he : {p : ℕ | p.Prime ∧ H p = 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨hp, he⟩
      have := hH.prime_pos p hp
      omega
    simp [weights, he]
  obtain ⟨htr, hb, ht⟩ := transform_data (a := weights H) (fun _ => Nat.cast_nonneg _)
    hz hr (div_pos hA hr) hcum
  obtain ⟨hs, hZ⟩ := logSeries_data hr hb ht
  obtain ⟨hp, hl⟩ := level_log (N := levels H) hC₁ hβ0 hN
  have hk := mul_pos (mul_pos (Real.Gamma_pos_of_pos (show 0 < r + 1 by positivity))
    (div_pos hA hr)) (zeta_data hr).2
  obtain ⟨he, hK⟩ := identify_powers hβ0 hβ1 hC₂ hr hk fun _ hd =>
    saddle_comparison (fun n => Nat.cast_nonneg _) hβ0 hβ1 hC₂ hp hl hZ
      (fun x hx => log_partition hH hx (log_prime_sum hH htr hx (hs x hx))) hd
  refine ⟨(eq_div_iff (by positivity)).mpr (by nlinarith),
    (eq_div_iff (by linarith)).mpr (by nlinarith), recover_constant hβ0 hC₂ hr he hK, ?_⟩
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have h := hcum.div_const (A / r)
    rw [div_self (div_pos hA hr).ne'] at h
    apply h.congr
    intro x
    rw [Pi.div_apply, div_div, mul_comm (x ^ r)]
    rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  positivity

end

end MetaMathlibExt
