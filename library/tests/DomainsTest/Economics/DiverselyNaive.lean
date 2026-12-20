/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.DiverselyNaive
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests of the exploitation cutoff

The type distribution is Lebesgue measure on `[0, 1]`. Period-1 utility and
cost are zero, and period-2 utility is the action. Types at most `1 / 2`
receive a contract allowing only the default action; higher types receive
transfer schedule `a - 1 / 2`, selecting action `0` under period-1 tastes
and action `1` under period-2 tastes. The menu is feasible and has expected
profit `1 / 4`. A finite-grid bound on all feasible, integrable competitors
establishes optimality. Applying the cutoff theorem gives the interior
cutoff `1 / 2`, with non-exploitative type `1 / 4` and exploitative type `3 / 4`.

## Main results

* `DomainsTest.Economics.DiverselyNaive.screening_bound`: a finite-grid bound
  on expected revenue under the stated monotonicity and incentive constraints.
* `DomainsTest.Economics.DiverselyNaive.TS_optimal`: optimality of the
  two-contract menu against all feasible, integrable competitors.
* `DomainsTest.Economics.DiverselyNaive.optimalMenu_cutoff`: a private regression
  test applying
  `MathlibExt.Economics.DiverselyNaiveWanted.diverselyNaive_exploitation_cutoff`
  to a feasible, integrable, optimal menu with exploitation.

## References

* K. Eliaz and R. Spiegler, "Contracting with diversely naive agents",
  Review of Economic Studies 73(3) (2006), 689–714, doi:10.1111/j.1467-937x.2006.00392.x:
  Section 3 (model, pp. 692–694), Section 4.1 (Observation 1 with IR/IC/UR/VR
  and `t = ⊤` off `{a^u_θ, a^v_θ}`, pp. 694–695; Definition 1 and Proposition 1,
  p. 695), proof of Proposition 1 in the Appendix (pp. 708–709).
-/

namespace DomainsTest.Economics.DiverselyNaive

open MathlibExt.Economics.DiverselyNaiveWanted
open MeasureTheory Set

/-- `DomainsTest.Economics.DiverselyNaive.μ0` is the type distribution:
Lebesgue measure restricted to `[0, 1]`. -/
private noncomputable def μ0 : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)

/-- `DomainsTest.Economics.DiverselyNaive.F0` is the distribution function of
`DomainsTest.Economics.DiverselyNaive.μ0`. -/
private noncomputable def F0 : ℝ → ℝ := fun x => (μ0 (Set.Iic x)).toReal

private theorem μ0_isProbability : MeasureTheory.IsProbabilityMeasure μ0 := by
  refine ⟨?_⟩
  change MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
    Set.univ = 1
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

private theorem μ0_supp : μ0 (Set.Icc (0 : ℝ) 1) = 1 := by
  change MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
    (Set.Icc (0 : ℝ) 1) = 1
  rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem iic_inter_icc (x : ℝ) :
    Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min x 1) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩

private theorem F0_eq (x : ℝ) : F0 x = max (min x 1) 0 := by
  have hvol : μ0 (Set.Iic x) = ENNReal.ofReal (min x 1) := by
    change MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
      (Set.Iic x) = _
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic, iic_inter_icc,
      Real.volume_Icc, sub_zero]
  change (μ0 (Set.Iic x)).toReal = _
  rw [hvol]
  rcases le_total 0 (min x 1) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]

private theorem F0_cont : Continuous F0 := by
  have heq : F0 = fun x => max (min x 1) 0 := funext F0_eq
  rw [heq]
  exact (continuous_id.min continuous_const).max continuous_const

private theorem F0_strictMono : StrictMonoOn F0 (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [F0_eq, F0_eq]
  have ha1 : a ≤ 1 := (Set.mem_Icc.mp ha).2
  have ha0 : (0 : ℝ) ≤ a := (Set.mem_Icc.mp ha).1
  have hb1 : b ≤ 1 := (Set.mem_Icc.mp hb).2
  have hb0 : (0 : ℝ) ≤ b := (Set.mem_Icc.mp hb).1
  rw [min_eq_left ha1, min_eq_left hb1, max_eq_left ha0, max_eq_left hb0]
  exact hab

private noncomputable def step (x q : ℝ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.piecewise (Ioc x 1) measurableSet_Ioc (SimpleFunc.const ℝ q) 0

private theorem step_apply (x q θ : ℝ) : step x q θ = if θ ∈ Ioc x 1 then q else 0 := by
  classical
  simp [step, SimpleFunc.coe_piecewise, Set.piecewise]

private theorem step_integral (x q : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ θ, step x q θ ∂μ0) = (1 - x) * q := by
  have := μ0_isProbability
  rw [← (step x q).integral_eq_integral (step x q).integrable_of_isFiniteMeasure]
  rw [step, SimpleFunc.integral_piecewise_zero, SimpleFunc.integral_const]
  have hs : Ioc x 1 ∩ Icc (0 : ℝ) 1 = Ioc x 1 :=
    inter_eq_left.mpr (fun θ hθ => ⟨hx.1.trans hθ.1.le, hθ.2⟩)
  change ((μ0.restrict (Ioc x 1)) univ).toReal * q = _
  rw [Measure.restrict_apply_univ, μ0, Measure.restrict_apply measurableSet_Ioc,
    hs, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]

/-- `DomainsTest.Economics.DiverselyNaive.screening_bound` bounds uniform
expected revenue when `R` is integrable, nondecreasing on `[0, 1]`, and
`R 0 ≤ 0`, and `D` is nondecreasing with values in `[0, 1]` on that interval.
The incentive bound `R y - R x ≤ y * (D y - D x)` holds for every pair of
types in `[0, 1]`. Finite grids give `1 / 4 + 1 / n`; arbitrarily fine grids
give `1 / 4`. -/
private theorem screening_bound (R D : ℝ → ℝ)
    (hR : Integrable R μ0) (h0 : R 0 ≤ 0)
    (hD : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ D x ∧ D x ≤ 1)
    (hm : MonotoneOn D (Icc (0 : ℝ) 1))
    (hRm : MonotoneOn R (Icc (0 : ℝ) 1))
    (hi : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      R y - R x ≤ y * (D y - D x)) :
    (∫ θ, R θ ∂μ0) ≤ 1 / 4 := by
  have := μ0_isProbability
  have hb : ∀ n : ℕ, 0 < n → (∫ θ, R θ ∂μ0) ≤ 1 / 4 + 1 / (n : ℝ) := by
    intro n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let x : ℕ → ℝ := fun i => (i : ℝ) / n
    have x0 : x 0 = 0 := by simp [x]
    have xn : x n = 1 := by simp [x, ne_of_gt hnR]
    have xm : ∀ i, i ≤ n → x i ∈ Icc (0 : ℝ) 1 := by
      intro i hi
      constructor
      · exact div_nonneg (Nat.cast_nonneg i) hnR.le
      · exact (div_le_one hnR).mpr (Nat.cast_le.mpr hi)
    have xmono : Monotone x := by
      intro i j hij
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hnR.le
    let d : ℕ → ℝ := fun i => D (x (i + 1)) - D (x i)
    let q : ℕ → ℝ := fun i => x (i + 1) * d i
    have hd : ∀ i ∈ Finset.range n, 0 ≤ d i := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      exact sub_nonneg.mpr (hm (xm i (Nat.le_of_lt hin))
        (xm (i + 1) hin) (xmono (Nat.le_succ i)))
    have hq : ∀ i ∈ Finset.range n, 0 ≤ q i := by
      intro i hi
      exact mul_nonneg (xm (i + 1) (Finset.mem_range.mp hi)).1 (hd i hi)
    have hgrid : ∀ k, k ≤ n → R (x k) ≤ ∑ i ∈ Finset.range k, q i := by
      intro k
      induction k with
      | zero => intro _; simpa [x0] using h0
      | succ k ih =>
        intro hk
        have hp := ih (Nat.le_of_succ_le hk)
        have h := hi (x k) (xm k (Nat.le_of_succ_le hk))
          (x (k + 1)) (xm (k + 1) hk)
        rw [Finset.sum_range_succ]
        change R (x (k + 1)) ≤ (∑ i ∈ Finset.range k, q i) +
          x (k + 1) * (D (x (k + 1)) - D (x k))
        linarith
    let f : ℝ → ℝ := fun θ => ∑ i ∈ Finset.range n, step (x i) (q i) θ
    have hfInt : Integrable f μ0 := by
      exact integrable_finsetSum _ (fun i _ => (step (x i) (q i)).integrable_of_isFiniteMeasure)
    have hf : ∀ θ ∈ Icc (0 : ℝ) 1, R θ ≤ f θ := by
      intro θ hθ
      let s := (Finset.range (n + 1)).filter (fun i => θ ≤ x i)
      have hs : s.Nonempty := ⟨n, by simp [s, xn, hθ.2]⟩
      obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image s id hs
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hθk : θ ≤ x k := (Finset.mem_filter.mp hk).2
      have hprefix : (∑ i ∈ Finset.range k, q i) =
          ∑ i ∈ Finset.range k, step (x i) (q i) θ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hix : x i < θ := by
          by_contra h
          have his : i ∈ s := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans hik.le hkn)), le_of_not_gt h⟩
          exact (not_le_of_gt hik) (hmin i his)
        rw [step_apply, ite_eq_left ⟨hix, hθ.2⟩]
      calc
        R θ ≤ R (x k) := hRm hθ (xm k hkn) hθk
        _ ≤ ∑ i ∈ Finset.range k, q i := hgrid k hkn
        _ = ∑ i ∈ Finset.range k, step (x i) (q i) θ := hprefix
        _ ≤ f θ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
          intro i hi _
          rw [step_apply]
          split_ifs <;> first | exact hq i hi | exact le_rfl
    have hae : R ≤ᵐ[μ0] f :=
      (ae_restrict_mem measurableSet_Icc).mono (fun θ hθ => hf θ hθ)
    have hc : ∀ i ∈ Finset.range n, (1 - x i) * x (i + 1) ≤ 1 / 4 + 1 / (n : ℝ) := by
      intro i hi
      have hxi := xm i (Nat.le_of_lt (Finset.mem_range.mp hi))
      have hxnext : x (i + 1) = x i + 1 / (n : ℝ) := by simp [x, Nat.cast_add, add_div]
      rw [hxnext]
      nlinarith [sq_nonneg (x i - 1 / 2), mul_nonneg hxi.1 (one_div_pos.mpr hnR).le]
    have hsum : ∑ i ∈ Finset.range n, d i ≤ 1 := by
      change (∑ i ∈ Finset.range n, (D (x (i + 1)) - D (x i))) ≤ 1
      rw [Finset.sum_range_sub (fun i => D (x i)), xn, x0]
      linarith [(hD 1 ⟨zero_le_one, le_rfl⟩).2, (hD 0 ⟨le_rfl, zero_le_one⟩).1]
    calc
      (∫ θ, R θ ∂μ0) ≤ ∫ θ, f θ ∂μ0 := integral_mono_ae hR hfInt hae
      _ = ∑ i ∈ Finset.range n, (1 - x i) * q i := by
        change (∫ θ, ∑ i ∈ Finset.range n, step (x i) (q i) θ ∂μ0) = _
        rw [integral_finsetSum (Finset.range n)
          (fun i _ => (step (x i) (q i)).integrable_of_isFiniteMeasure)]
        apply Finset.sum_congr rfl
        intro i hi
        exact step_integral (x i) (q i) (xm i (Nat.le_of_lt (Finset.mem_range.mp hi)))
      _ ≤ ∑ i ∈ Finset.range n, (1 / 4 + 1 / (n : ℝ)) * d i := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [q]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc i hi) (hd i hi)
      _ = (1 / 4 + 1 / (n : ℝ)) * ∑ i ∈ Finset.range n, d i := by rw [Finset.mul_sum]
      _ ≤ (1 / 4 + 1 / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / 4 + 1 / (n : ℝ) := mul_one _
  by_contra h
  have hε : 0 < (∫ θ, R θ ∂μ0) - 1 / 4 := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h := hb (n + 1) (Nat.succ_pos n)
  simp only [Nat.cast_add, Nat.cast_one] at h
  linarith

private noncomputable def tDefault : Contract := fun a => if a = 0 then 0 else ⊤

private noncomputable def tSubsidized : Contract := fun a => ((a - 1 / 2 : ℝ) : EReal)

open scoped Classical in
private noncomputable def TS : ℝ → Contract :=
  fun θ => if θ ≤ 1 / 2 then tDefault else tSubsidized

open scoped Classical in
private noncomputable def AvS : ℝ → ℝ := fun θ => if θ ≤ 1 / 2 then 0 else 1

private theorem pay_default : pay tDefault 0 = 0 := by
  simp [pay, tDefault]

private theorem default_allowed {a : ℝ} (ha : a ∈ allowed tDefault) : a = 0 := by
  by_contra h
  exact ha (by simp [tDefault, h])

private theorem pay_subsidized (a : ℝ) : pay tSubsidized a = a - 1 / 2 := by
  unfold pay tSubsidized
  rw [EReal.toReal_coe]

private theorem TS_feasible : IsMenuFeasible (fun _ => 0) (fun a => a) TS (fun _ => 0) AvS := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ _ a _
    simp only [TS]
    split_ifs
    · dsimp [tDefault]
      split_ifs
      · exact EReal.zero_ne_bot
      · exact top_ne_bot
    · exact EReal.coe_ne_bot _
  · intro θ _
    by_cases h : θ ≤ 1 / 2
    · simp only [TS, ite_eq_left h]
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · simp [allowed, tDefault]
      · intro a ha
        rw [default_allowed ha.1]
    · simp only [TS, ite_eq_right h]
      refine ⟨⟨le_rfl, zero_le_one⟩, EReal.coe_ne_top _, ?_⟩
      intro a ha
      simp only [pay_subsidized]
      linarith [ha.2.1]
  · intro θ _
    by_cases h : θ ≤ 1 / 2
    · simp only [TS, AvS, ite_eq_left h]
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · simp [allowed, tDefault]
      · intro a ha
        rw [default_allowed ha.1]
    · simp only [TS, AvS, ite_eq_right h]
      refine ⟨⟨zero_le_one, le_rfl⟩, EReal.coe_ne_top _, ?_⟩
      intro a _
      simp only [pay_subsidized]
      linarith
  · intro θ _
    by_cases h : θ ≤ 1 / 2
    · simp only [TS, AvS, ite_eq_left h, perceivedValue, pay_default]
      norm_num
    · simp only [TS, AvS, ite_eq_right h, perceivedValue, pay_subsidized]
      linarith [lt_of_not_ge h]
  · intro θ _ θ' _
    by_cases h : θ ≤ 1 / 2 <;> by_cases h' : θ' ≤ 1 / 2
    · simp only [TS, AvS, ite_eq_left h, ite_eq_left h', perceivedValue, pay_default]
      exact le_rfl
    · simp only [TS, AvS, ite_eq_left h, ite_eq_right h', perceivedValue,
        pay_default, pay_subsidized]
      linarith
    · simp only [TS, AvS, ite_eq_right h, ite_eq_left h', perceivedValue,
        pay_default, pay_subsidized]
      linarith [lt_of_not_ge h]
    · simp only [TS, AvS, ite_eq_right h, ite_eq_right h', perceivedValue, pay_subsidized]
      exact le_rfl

private theorem TS_profit (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    principalProfit (TS θ) (fun _ => 0) (AvS θ) = step (1 / 2) (1 / 2) θ := by
  rw [step_apply]
  by_cases h : θ ≤ 1 / 2
  · simp only [TS, AvS, ite_eq_left h, principalProfit, pay_default, sub_zero]
    rw [ite_eq_right (fun hm => (not_lt_of_ge h) hm.1)]
  · simp only [TS, AvS, ite_eq_right h, principalProfit, pay_subsidized]
    rw [ite_eq_left ⟨lt_of_not_ge h, hθ.2⟩]
    norm_num

private theorem TS_integrable : Integrable
    (fun θ => principalProfit (TS θ) (fun _ => 0) (AvS θ)) μ0 := by
  have := μ0_isProbability
  exact (step (1 / 2) (1 / 2)).integrable_of_isFiniteMeasure.congr
    ((ae_restrict_mem measurableSet_Icc).mono (fun θ hθ => (TS_profit θ hθ).symm))

private theorem TS_expected : expectedProfit μ0 TS (fun _ => 0) AvS = 1 / 4 := by
  change (∫ θ, principalProfit (TS θ) (fun _ => 0) (AvS θ) ∂μ0) = _
  have hs : ∀ᵐ θ ∂μ0, θ ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have he := integral_congr_ae (hs.mono (fun θ hθ => TS_profit θ hθ))
  rw [he, step_integral (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num

private theorem TS_optimal (T : ℝ → Contract) (Au Av : ℝ → ℝ)
    (hfeas : IsMenuFeasible (fun _ => 0) (fun a => a) T Au Av)
    (hInt : Integrable (fun θ => principalProfit (T θ) (fun _ => 0) (Av θ)) μ0) :
    expectedProfit μ0 T (fun _ => 0) Av ≤ expectedProfit μ0 TS (fun _ => 0) AvS := by
  rw [TS_expected]
  let R : ℝ → ℝ := fun θ => pay (T θ) (Av θ)
  let D : ℝ → ℝ := fun θ => pay (T θ) (Av θ) - pay (T θ) (Au θ)
  obtain ⟨_, hbru, hbrv, hpart, hic⟩ := hfeas
  have hD : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ D θ ∧ D θ ≤ 1 := by
    intro θ hθ
    obtain ⟨hau, hallu, hmaxu⟩ := hbru θ hθ
    obtain ⟨hav, hallv, hmaxv⟩ := hbrv θ hθ
    have hu := hmaxu (Av θ) ⟨hallv, hav⟩
    have hv := hmaxv (Au θ) ⟨hallu, hau⟩
    dsimp [D]
    constructor <;> linarith [hau.1, hav.2]
  have hinc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      x * (D y - D x) ≤ R y - R x ∧ R y - R x ≤ y * (D y - D x) := by
    intro x hx y hy
    have hxy := hic x hx y hy
    have hyx := hic y hy x hx
    simp only [perceivedValue] at hxy hyx
    dsimp [R, D]
    constructor <;> nlinarith
  have hmono : MonotoneOn D (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · obtain ⟨hl, hu⟩ := hinc x hx y hy
      nlinarith
  have hRmono : MonotoneOn R (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have h := (hinc x hx y hy).1
    have hd := hmono hx hy hxy
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hd)]
  have h0 := hpart 0 ⟨le_rfl, zero_le_one⟩
  simp only [perceivedValue, zero_mul, sub_zero, one_mul] at h0
  have hb := screening_bound R D (by simpa [R, principalProfit] using hInt)
    (by dsimp [R]; linarith) hD hmono hRmono (fun x hx y hy => (hinc x hx y hy).2)
  simpa only [expectedProfit, principalProfit, sub_zero] using hb

private theorem TS_exploitative_iff (θ : ℝ) :
    Exploitative (fun _ => 0) (TS θ) (AvS θ) ↔ 1 / 2 < θ := by
  by_cases h : θ ≤ 1 / 2
  · simp only [TS, AvS, ite_eq_left h, Exploitative, pay_default]
    constructor
    · exact fun h => (lt_irrefl 0 h).elim
    · exact fun h' => (not_lt_of_ge h h').elim
  · simp only [TS, AvS, ite_eq_right h, Exploitative, pay_subsidized]
    constructor
    · exact fun _ => lt_of_not_ge h
    · intro _
      norm_num

/-- `DomainsTest.Economics.DiverselyNaive.optimalMenu_cutoff` is a private
regression test applying
`MathlibExt.Economics.DiverselyNaiveWanted.diverselyNaive_exploitation_cutoff`
to an optimal menu. It identifies the interior cutoff and exercises both
sides at types strictly inside `[0, 1]`. -/
private theorem optimalMenu_cutoff : ∃ θhat ∈ Icc (0 : ℝ) 1,
    (∀ θ ∈ Icc (0 : ℝ) 1, θhat < θ → Exploitative (fun _ => 0) (TS θ) (AvS θ)) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, θ < θhat → ¬Exploitative (fun _ => 0) (TS θ) (AvS θ)) ∧
    θhat = 1 / 2 ∧
    ¬Exploitative (fun _ => 0) (TS (1 / 4)) (AvS (1 / 4)) ∧
    Exploitative (fun _ => 0) (TS (3 / 4)) (AvS (3 / 4)) := by
  obtain ⟨θhat, hmem, hhigh, hlow⟩ := diverselyNaive_exploitation_cutoff
    (fun _ => 0) (fun a => a) (fun _ => 0) F0 TS (fun _ => 0) AvS μ0
    continuous_const.continuousOn rfl continuous_id.continuousOn monotoneOn_const
    μ0_isProbability μ0_supp (fun _ => rfl) F0_cont F0_strictMono TS_feasible
    TS_integrable TS_optimal
  have heq : θhat = 1 / 2 := by
    apply le_antisymm
    · by_contra h
      have hlt : 1 / 2 < θhat := lt_of_not_ge h
      have hm : (θhat + 1 / 2) / 2 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hmem.1, hmem.2]
      have hx := hlow _ hm (by linarith)
      exact hx ((TS_exploitative_iff _).mpr (by linarith))
    · by_contra h
      have hlt : θhat < 1 / 2 := lt_of_not_ge h
      have hm : (θhat + 1 / 2) / 2 ∈ Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hmem.1, hmem.2]
      have hx := (TS_exploitative_iff _).mp (hhigh _ hm (by linarith))
      linarith
  refine ⟨θhat, hmem, hhigh, hlow, heq, ?_, ?_⟩
  · exact hlow (1 / 4) ⟨by norm_num, by norm_num⟩ (by rw [heq]; norm_num)
  · exact hhigh (3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [heq]; norm_num)

end DomainsTest.Economics.DiverselyNaive
