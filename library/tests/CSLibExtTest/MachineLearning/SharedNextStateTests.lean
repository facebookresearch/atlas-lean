/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SharedNextState
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.Statistics.UncorrelatedSumVariance

/-!
# Tests for two states that lead to the same place

Runs are made of independent fair signs: the first payment of a run is a fair sign, and its
return is a constant plus `h` fair signs, so that it has the variance `h`.

* Two starts with one run each and one meeting point: the comparison of the pooled estimates has
  the variance `2`, that of the own averages `2 + 2γ²` for `h = 1` and `2 + 200γ²` for `h = 100`.
* Two runs from each of two starts, with return means `1` and `0` and the variance `1`: the
  threshold of the comparison holds with equality, and both mean squared errors are `1 + γ²`.
* With one start the two estimates are equal.
* One run from each of two starts with the means `0` and `h = 1`: the own average has the variance
  `1 + γ²`, the pooled estimate `1 + γ²/2`, and the difference of the pooled estimates is the
  difference of the first payments at every outcome.
* Beyond the threshold, with two runs from each of two starts, return means `2` and `0`, the
  variance `1` and `γ = 1`: the pooled comparison has the mean squared error `5`, the own one `2`.
* A start without runs that shares its meeting point with one observed run of return `1`: its own
  average is `0`, its pooled estimate `γ`.
-/

open MeasureTheory ProbabilityTheory Finset

open Cslib.MachineLearning.SharedNextState

namespace CSLibExtTest.MachineLearning.SharedNextState

/-! ### Fair signs -/

-- The fair law on `Bool`.
@[nolint docBlame]
private noncomputable abbrev fair : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

-- The sign `1` or `-1`.
@[nolint docBlame]
private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem integral_sgn : ∫ b, sgn b ∂fair = 0 := by
  have hS : MeasurableSet {b : Bool | b = true} := measurableSet_singleton true
  have hsgn : sgn = fun b ↦ 2 * {b : Bool | b = true}.indicator 1 b - 1 := by
    funext b
    cases b <;> simp [sgn]
    norm_num
  have hi : Integrable ({b : Bool | b = true}.indicator (1 : Bool → ℝ)) fair :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [hsgn, integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hS, integral_const, probReal_univ, smul_eq_mul, mul_one, fair,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ hS rfl (by simp)]
  norm_num

variable {κ : Type} [Fintype κ]

-- Independent fair coins indexed by `κ`.
@[nolint docBlame]
private noncomputable abbrev coins (κ : Type) [Fintype κ] : Measure (κ → Bool) :=
  Measure.pi fun _ ↦ fair

omit [Fintype κ] in
private theorem measurable_coin (k : κ) : Measurable fun ω : κ → Bool ↦ sgn (ω k) :=
  (measurable_of_countable sgn).comp (measurable_pi_apply k)

private theorem memLp_coin (k : κ) : MemLp (fun ω : κ → Bool ↦ sgn (ω k)) 2 (coins κ) :=
  MemLp.of_bound (measurable_coin k).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by cases ω k <;> simp [sgn])

private theorem integral_coin (k : κ) : ∫ ω, sgn (ω k) ∂coins κ = 0 := by
  have h := measurePreserving_eval (fun _ : κ ↦ fair) k
  change ∫ ω, sgn (Function.eval k ω) ∂coins κ = 0
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_countable sgn).aestronglyMeasurable, h.map_eq, integral_sgn]

private theorem variance_coin (k : κ) : Var[fun ω : κ → Bool ↦ sgn (ω k); coins κ] = 1 := by
  rw [variance_eq_sub (memLp_coin k)]
  have h2 : (fun ω : κ → Bool ↦ sgn (ω k)) ^ 2 = fun _ ↦ 1 := by
    funext ω
    cases ω k <;> simp [sgn]
  rw [h2, integral_const, probReal_univ, integral_coin]
  norm_num

private theorem cov_coin [DecidableEq κ] {k l : κ} (hkl : k ≠ l) :
    cov[fun ω : κ → Bool ↦ sgn (ω k), fun ω ↦ sgn (ω l); coins κ] = 0 := by
  have hind : iIndepFun (fun k (ω : κ → Bool) ↦ sgn (ω k)) (coins κ) :=
    iIndepFun_pi (X := fun _ ↦ sgn) fun _ ↦ (measurable_of_countable sgn).aemeasurable
  exact (hind.indepFun hkl).covariance_eq_zero (memLp_coin k) (memLp_coin l)

/-! ### Runs made of fair signs -/

variable {R : Type} [Fintype R] {h : ℕ}

-- The first payment of run `r`: a fair sign.
@[nolint docBlame]
private def pay (r : R) (ω : R ⊕ (R × Fin h) → Bool) : ℝ := sgn (ω (Sum.inl r))

-- The return of run `r`: `c r` plus `h` fair signs.
@[nolint docBlame]
private def ret (c : R → ℝ) (r : R) (ω : R ⊕ (R × Fin h) → Bool) : ℝ :=
  c r + ∑ t : Fin h, sgn (ω (Sum.inr (r, t)))

private theorem memLp_pay (r : R) : MemLp (pay (h := h) r) 2 (coins _) := memLp_coin _

private theorem memLp_sum (r : R) :
    MemLp (fun ω : R ⊕ (R × Fin h) → Bool ↦ ∑ t : Fin h, sgn (ω (Sum.inr (r, t)))) 2
      (coins _) :=
  memLp_finsetSum _ fun _ _ ↦ memLp_coin _

private theorem memLp_ret (c : R → ℝ) (r : R) : MemLp (ret (h := h) c r) 2 (coins _) :=
  (memLp_const (c r)).add (memLp_sum r)

private theorem cov_pay_pay [DecidableEq R] {r r' : R} (hr : r ≠ r') :
    cov[pay (h := h) r, pay r'; coins _] = 0 :=
  cov_coin fun e ↦ hr (Sum.inl_injective e)

private theorem cov_pay_ret [DecidableEq R] (c : R → ℝ) (r r' : R) :
    cov[pay (h := h) r, ret c r'; coins _] = 0 := by
  change cov[pay r, fun ω ↦ c r' + ∑ t : Fin h, sgn (ω (Sum.inr (r', t))); coins _] = 0
  rw [covariance_const_add_right ((memLp_sum r').integrable one_le_two),
    covariance_fun_sum_right (fun t ↦ memLp_coin _) (memLp_pay r)]
  exact Finset.sum_eq_zero fun t _ ↦ cov_coin Sum.inl_ne_inr

private theorem cov_ret_ret [DecidableEq R] (c : R → ℝ) {r r' : R} (hr : r ≠ r') :
    cov[ret (h := h) c r, ret c r'; coins _] = 0 := by
  change cov[fun ω ↦ c r + ∑ t : Fin h, sgn (ω (Sum.inr (r, t))),
    fun ω ↦ c r' + ∑ t : Fin h, sgn (ω (Sum.inr (r', t))); coins _] = 0
  rw [covariance_const_add_left ((memLp_sum r).integrable one_le_two),
    covariance_const_add_right ((memLp_sum r').integrable one_le_two),
    covariance_fun_sum_left (fun t ↦ memLp_coin _) (memLp_sum r')]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [covariance_fun_sum_right (fun t ↦ memLp_coin _) (memLp_coin _)]
  exact Finset.sum_eq_zero fun t' _ ↦ cov_coin fun e ↦ hr (congrArg Prod.fst
    (Sum.inr_injective e))

private theorem integral_pay (r : R) : ∫ ω, pay (h := h) r ω ∂coins _ = 0 := integral_coin _

private theorem variance_pay (r : R) : Var[pay (h := h) r; coins _] = 1 := variance_coin _

private theorem integral_ret (c : R → ℝ) (r : R) : ∫ ω, ret (h := h) c r ω ∂coins _ = c r := by
  simp only [ret]
  rw [integral_add (integrable_const _) ((memLp_sum r).integrable one_le_two), integral_const,
    integral_finsetSum _ fun t _ ↦ (memLp_coin _).integrable one_le_two]
  simp [integral_coin]

private theorem variance_ret [DecidableEq R] (c : R → ℝ) (r : R) :
    Var[ret (h := h) c r; coins _] = h := by
  change Var[fun ω ↦ c r + ∑ t : Fin h, sgn (ω (Sum.inr (r, t))); coins _] = h
  rw [variance_const_add (memLp_sum r).aestronglyMeasurable,
    MathlibExt.Probability.Finance.VarianceAnnualization.variance_sum_eq_card_mul_of_uncorrelated
      (fun _ ↦ memLp_coin _) (fun _ ↦ variance_coin _)
      (fun t t' ht ↦ cov_coin fun e ↦ ht (congrArg Prod.snd (Sum.inr_injective e))),
    Fintype.card_fin, mul_one]

/-! ### Two starts with one run each -/

-- One run from each of two starts, which reach one meeting point: the comparison of the pooled
-- estimates has variance `2`, that of the own averages `2 + 2γ²h`, for `h = 1` and `h = 100`.
example (γ : ℝ) :
    Var[fun ω ↦ pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ (pay (h := 1))
        (ret fun _ ↦ 0) true ω -
      pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ pay (ret fun _ ↦ 0) false ω; coins _] =
        2 ∧
    Var[fun ω ↦ ownAverage (fun r : Bool ↦ r) γ (pay (h := 1)) (ret fun _ ↦ 0) true ω -
      ownAverage (fun r : Bool ↦ r) γ pay (ret fun _ ↦ 0) false ω; coins _] = 2 + 2 * γ ^ 2 ∧
    Var[fun ω ↦ pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ (pay (h := 100))
        (ret fun _ ↦ 0) true ω -
      pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ pay (ret fun _ ↦ 0) false ω; coins _] =
        2 ∧
    Var[fun ω ↦ ownAverage (fun r : Bool ↦ r) γ (pay (h := 100)) (ret fun _ ↦ 0) true ω -
      ownAverage (fun r : Bool ↦ r) γ pay (ret fun _ ↦ 0) false ω; coins _] =
        2 + 200 * γ ^ 2 := by
  have hc : ∀ r : Bool, runCount (fun r : Bool ↦ r) r = 1 := fun r ↦ by
    cases r <;> decide
  have h1 := variance_sub_estimates (s2 := fun _ ↦ 1) (v := 1) (next := fun _ : Bool ↦ ())
    (start := fun r : Bool ↦ r) (X := pay (h := 1)) (G := ret fun _ ↦ 0)
    (γ := γ) (memLp_pay (h := 1)) (memLp_ret _) (fun r r' hr ↦ cov_pay_pay hr)
    (fun r r' hr ↦ cov_ret_ret _ hr) (cov_pay_ret _) variance_pay
    (fun r ↦ by rw [variance_ret]; norm_num) (i := true) (j := false) (by decide) rfl
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  have h2 := variance_sub_estimates (s2 := fun _ ↦ 1) (v := 100) (next := fun _ : Bool ↦ ())
    (start := fun r : Bool ↦ r) (X := pay (h := 100)) (G := ret fun _ ↦ 0)
    (γ := γ) (memLp_pay (h := 100)) (memLp_ret _) (fun r r' hr ↦ cov_pay_pay hr)
    (fun r r' hr ↦ cov_ret_ret _ hr) (cov_pay_ret _) variance_pay
    (fun r ↦ by rw [variance_ret]; norm_num) (i := true) (j := false) (by decide) rfl
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  simp only [hc] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1]; norm_num
  · rw [h1.2]; norm_num; ring
  · rw [h2.1]; norm_num
  · rw [h2.2]; norm_num; ring

/-! ### A meeting point that only looks the same -/

-- Two runs from each of two starts, whose returns have the means `1` and `0` and the variance
-- `1`: `(1 - 0)² = 1 ⋅ (1/2 + 1/2)`, so both comparisons have the mean squared error `1 + γ²`,
-- and the threshold of the comparison holds with equality.
example (γ : ℝ) (hγ : γ ≠ 0) :
    ∫ ω, (pooledEstimate (fun r : Bool × Bool ↦ r.1) (fun _ ↦ ()) γ (pay (h := 1))
        (ret fun r ↦ if r.1 then 1 else 0) true ω -
      pooledEstimate (fun r : Bool × Bool ↦ r.1) (fun _ ↦ ()) γ pay
        (ret fun r ↦ if r.1 then 1 else 0) false ω - (0 + γ * 1 - (0 + γ * 0))) ^ 2 ∂coins _ =
        1 + γ ^ 2 ∧
    ∫ ω, (ownAverage (fun r : Bool × Bool ↦ r.1) γ (pay (h := 1))
        (ret fun r ↦ if r.1 then 1 else 0) true ω -
      ownAverage (fun r : Bool × Bool ↦ r.1) γ pay
        (ret fun r ↦ if r.1 then 1 else 0) false ω - (0 + γ * 1 - (0 + γ * 0))) ^ 2 ∂coins _ =
        1 + γ ^ 2 ∧
    ∫ ω, (pooledEstimate (fun r : Bool × Bool ↦ r.1) (fun _ ↦ ()) γ (pay (h := 1))
        (ret fun r ↦ if r.1 then 1 else 0) true ω -
      pooledEstimate (fun r : Bool × Bool ↦ r.1) (fun _ ↦ ()) γ pay
        (ret fun r ↦ if r.1 then 1 else 0) false ω - (0 + γ * 1 - (0 + γ * 0))) ^ 2 ∂coins _ ≤
    ∫ ω, (ownAverage (fun r : Bool × Bool ↦ r.1) γ (pay (h := 1))
        (ret fun r ↦ if r.1 then 1 else 0) true ω -
      ownAverage (fun r : Bool × Bool ↦ r.1) γ pay
        (ret fun r ↦ if r.1 then 1 else 0) false ω - (0 + γ * 1 - (0 + γ * 0))) ^ 2 ∂coins _ := by
  have hc : ∀ r : Bool, runCount (fun r : Bool × Bool ↦ r.1) r = 2 := fun r ↦ by
    cases r <;> decide
  have h := integral_sq_sub_estimates (a := fun _ ↦ 0) (s2 := fun _ ↦ 1) (v := 1)
    (g := fun i : Bool ↦ if i then 1 else 0) (next := fun _ : Bool ↦ ()) (γ := γ)
    (start := fun r : Bool × Bool ↦ r.1) (X := pay (h := 1))
    (G := ret fun r ↦ if r.1 then 1 else 0)
    (memLp_pay (h := 1)) (memLp_ret _) (fun r r' hr ↦ cov_pay_pay hr)
    (fun r r' hr ↦ cov_ret_ret _ hr) (cov_pay_ret _) integral_pay variance_pay
    (fun r ↦ by rw [integral_ret]) (fun r ↦ by rw [variance_ret]; norm_num) (i := true)
    (j := false) (by decide) rfl (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  simp only [hc, ite_true, Bool.false_eq_true, ite_false] at h
  refine ⟨?_, ?_, (h.2.2.2 hγ).2 (by norm_num)⟩
  · rw [h.2.1]
    norm_num
  · rw [h.2.2.1]
    norm_num

/-! ### One start -/

-- With one start the two estimates are equal.
example (start : R → Unit) (γ : ℝ) (X G : R → (R → Bool) → ℝ) :
    pooledEstimate start (fun _ ↦ ()) γ X G () = ownAverage start γ X G () :=
  pooledEstimate_eq_ownAverage start (Function.injective_of_subsingleton _) γ X G ()

/-! ### Theorem 1 with one run per start -/

-- One run from each of two starts with one meeting point, `h = 1` and the means `0`: both
-- estimates have the mean `0`, the own average has the variance `1 + γ²`, the pooled estimate the
-- variance `1 + γ²/2`, which is no greater, and the difference of the pooled estimates is the
-- difference of the first payments at every outcome.
example (γ : ℝ) :
    ∫ ω, ownAverage (fun r : Bool ↦ r) γ (pay (h := 1)) (ret fun _ ↦ 0) true ω ∂coins _ = 0 ∧
    ∫ ω, pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ (pay (h := 1)) (ret fun _ ↦ 0) true ω
        ∂coins _ = 0 ∧
    Var[ownAverage (fun r : Bool ↦ r) γ (pay (h := 1)) (ret fun _ ↦ 0) true; coins _] =
        1 + γ ^ 2 ∧
    Var[pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ (pay (h := 1)) (ret fun _ ↦ 0) true;
        coins _] = 1 + γ ^ 2 / 2 ∧
    Var[pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ (pay (h := 1)) (ret fun _ ↦ 0) true;
        coins _] ≤
      Var[ownAverage (fun r : Bool ↦ r) γ (pay (h := 1)) (ret fun _ ↦ 0) true; coins _] ∧
    ∀ ω, pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ (pay (h := 1)) (ret fun _ ↦ 0) true ω -
        pooledEstimate (fun r : Bool ↦ r) (fun _ ↦ ()) γ pay (ret fun _ ↦ 0) false ω =
      pay true ω - pay false ω := by
  have hc : ∀ r : Bool, runCount (fun r : Bool ↦ r) r = 1 := fun r ↦ by
    cases r <;> decide
  have hm : meetCount (fun r : Bool ↦ r) (fun _ ↦ ()) true = 2 := by decide
  have h := integral_variance_estimates (a := fun _ ↦ 0) (s2 := fun _ ↦ 1) (v := 1) (g := 0)
    (next := fun _ : Bool ↦ ()) (γ := γ) (start := fun r : Bool ↦ r) (X := pay (h := 1))
    (G := ret fun _ ↦ 0) (memLp_pay (h := 1)) (memLp_ret _) (fun r r' hr ↦ cov_pay_pay hr)
    (fun r r' hr ↦ cov_ret_ret _ hr) (cov_pay_ret _) integral_pay variance_pay
    (fun r ↦ by rw [integral_ret]) (fun r ↦ by rw [variance_ret]; norm_num) (i := true)
    (by rw [hc]; norm_num)
  rw [hc, hm] at h
  refine ⟨?_, ?_, ?_, ?_, h.2.2.2.2, fun ω ↦ ?_⟩
  · rw [h.1]
    norm_num
  · rw [h.2.1]
    norm_num
  · rw [h.2.2.1]
    norm_num
  · rw [h.2.2.2.1]
    norm_num
  · rw [pooledEstimate_sub_pooledEstimate (fun r : Bool ↦ r) (fun _ : Bool ↦ ()) γ (pay (h := 1))
      (ret fun _ ↦ 0) (i := true) (j := false) rfl ω]
    simp only [hc, Nat.cast_one, div_one]
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_bool, Fintype.sum_bool]
    simp

/-! ### Beyond the threshold -/

-- Two runs from each of two starts, return means `2` and `0`, the variance `1` and `γ = 1`: the
-- gap `4` exceeds `1 ⋅ (1/2 + 1/2)`, and the pooled comparison has the mean squared error `5`,
-- the own comparison `2`.
example :
    ∫ ω, (pooledEstimate (fun r : Bool × Bool ↦ r.1) (fun _ ↦ ()) 1 (pay (h := 1))
        (ret fun r ↦ if r.1 then 2 else 0) true ω -
      pooledEstimate (fun r : Bool × Bool ↦ r.1) (fun _ ↦ ()) 1 pay
        (ret fun r ↦ if r.1 then 2 else 0) false ω - (0 + 1 * 2 - (0 + 1 * 0))) ^ 2 ∂coins _ =
        5 ∧
    ∫ ω, (ownAverage (fun r : Bool × Bool ↦ r.1) 1 (pay (h := 1))
        (ret fun r ↦ if r.1 then 2 else 0) true ω -
      ownAverage (fun r : Bool × Bool ↦ r.1) 1 pay
        (ret fun r ↦ if r.1 then 2 else 0) false ω - (0 + 1 * 2 - (0 + 1 * 0))) ^ 2 ∂coins _ =
        2 := by
  have hc : ∀ r : Bool, runCount (fun r : Bool × Bool ↦ r.1) r = 2 := fun r ↦ by
    cases r <;> decide
  have h := integral_sq_sub_estimates (a := fun _ ↦ 0) (s2 := fun _ ↦ 1) (v := 1)
    (g := fun i : Bool ↦ if i then 2 else 0) (next := fun _ : Bool ↦ ()) (γ := 1)
    (start := fun r : Bool × Bool ↦ r.1) (X := pay (h := 1))
    (G := ret fun r ↦ if r.1 then 2 else 0)
    (memLp_pay (h := 1)) (memLp_ret _) (fun r r' hr ↦ cov_pay_pay hr)
    (fun r r' hr ↦ cov_ret_ret _ hr) (cov_pay_ret _) integral_pay variance_pay
    (fun r ↦ by rw [integral_ret]) (fun r ↦ by rw [variance_ret]; norm_num) (i := true)
    (j := false) (by decide) rfl (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  simp only [hc, ite_true, Bool.false_eq_true, ite_false] at h
  refine ⟨?_, ?_⟩
  · rw [h.2.1]
    norm_num
  · rw [h.2.2.1]
    norm_num

/-! ### A start without runs -/

-- A start without runs that shares its meeting point with one observed run of return `1`: its
-- own average is `0`, its pooled estimate `γ`.
example (γ : ℝ) (X : Unit → Unit → ℝ) :
    ownAverage (fun _ : Unit ↦ true) γ X (fun _ _ ↦ 1) false () = 0 ∧
      pooledEstimate (fun _ : Unit ↦ true) (fun _ ↦ ()) γ X (fun _ _ ↦ 1) false () = γ := by
  have h0 : runCount (fun _ : Unit ↦ true) false = 0 := by decide
  have h1 : meetCount (fun _ : Unit ↦ true) (fun _ ↦ ()) false = 1 := by decide
  refine ⟨?_, ?_⟩
  · simp [ownAverage, h0]
  · simp only [pooledEstimate, h0, h1]
    simp

end CSLibExtTest.MachineLearning.SharedNextState
