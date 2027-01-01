/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomAveragingSteps
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for random averaging steps

The steps are independent, and the step $k$ takes the value $2/(r + k + 1)$ with probability
$(r + k + 1)/(2(r + k))$ and the value $0$ otherwise. The start is $x_0 = 10$ and the observations
are $x_1 = 1$, $x_2 = 2$, $x_3 = 6$.

* For $r = 0$: after one step the estimate is $x_1$ with variance $0$; after two steps its variance
  is $1/12$; after three steps its mean is $3$ and its variance $7/6$.
* For $r = 1$: after three steps the mean is $19/4$ and the variance $203/80$, the mean and the
  variance of the average of $10, 1, 2, 6$ under the Dirichlet weights of parameters
  $1, 1, 1, 1$.
* Under the flat Dirichlet law on two weights, the average of $0$ and $1$ has the mean $1/2$ and
  the variance $1/12$.
* A negative weight $r = -1/2$ of the start, with the deterministic steps $1/(r + k)$: after two
  steps the mean is the weighted mean $-4/3$.
* Equal observations and $r = 0$: no spread.
* Uncorrelated observations: two fair coins, for which the mean variance is $1/24$.
* The step laws: the Beta law with parameters $1$ and $1$, and the two-point law for $a = 1$, a
  point mass at $1$.

Every hypothesis is proved.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomAveragingStepsTests

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.RandomAveragingSteps

-- The law of the step `k` for the weight `r` of the start.
private noncomputable def law (r : ℝ) (k : ℕ) : Measure ℝ :=
  bernoulliMeasure (2 / (r + k + 1)) 0 (Set.projIcc 0 1 zero_le_one ((r + k + 1) / (2 * (r + k))))

private instance (r : ℝ) (k : ℕ) : IsProbabilityMeasure (law r k) := by
  unfold law; infer_instance

-- Independent steps.
private noncomputable def P (r : ℝ) : Measure (ℕ → ℝ) := Measure.infinitePi (law r)

private instance (r : ℝ) : IsProbabilityMeasure (P r) := by
  unfold P; infer_instance

private lemma indep (r : ℝ) : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) (P r) :=
  iIndepFun_infinitePi (P := law r) (X := fun _ => id) fun _ => measurable_id

private lemma integral_eval (r : ℝ) (k : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, f (ω k) ∂P r = ∫ y, f y ∂law r k := by
  rw [← Measure.infinitePi_map_eval (law r) k, integral_map (measurable_pi_apply k).aemeasurable
    hf.aestronglyMeasurable]
  rfl

private lemma memLp_eval (r : ℝ) (k : ℕ) : MemLp (fun ω : ℕ → ℝ => ω k) 2 (P r) := by
  have h : MemLp id 2 (law r k) := by
    unfold law
    rw [bernoulliMeasure_def]
    exact (memLp_dirac (by simp)).smul_measure_nnreal.add_measure
      (memLp_dirac (by simp)).smul_measure_nnreal
  exact h.comp_measurePreserving (measurePreserving_eval_infinitePi (law r) k)

-- The two moments of the step `k ≥ 1`.
private lemma moments (r : ℝ) (hr : 0 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ω k ∂P r = 1 / (r + k) ∧ ∫ ω, ω k ^ 2 ∂P r = 2 / ((r + k) * (r + k + 1)) := by
  have ha : 1 ≤ r + k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨p, hp, h1, h2, -⟩ := (step_laws (r + k)).2 ha
  have hlaw : law r k = bernoulliMeasure (2 / (r + k + 1)) 0 p := by
    unfold law
    congr 1
    apply Subtype.ext
    have hmem : (r + k + 1) / (2 * (r + k)) ∈ Set.Icc (0 : ℝ) 1 := hp ▸ p.2
    rw [Set.projIcc_of_mem _ hmem, hp]
  have e1 := integral_eval r k id measurable_id
  have e2 := integral_eval r k (fun y => y ^ 2) (measurable_id.pow_const 2)
  simp only [id] at e1
  rw [hlaw] at e1 e2
  exact ⟨e1.trans h1, e2.trans h2⟩

-- The hypotheses of the theorems on the steps, for `n` steps.
private lemma hyps (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (∀ k ∈ Icc 1 n, Measurable (fun ω : ℕ → ℝ => ω k)) ∧
    (∀ k ∈ Icc 1 n, MemLp (fun ω : ℕ → ℝ => ω k) 2 (P r)) ∧
    (∀ k ∈ Icc 1 n, ∫ ω, ω k ∂P r = 1 / (r + k)) ∧
    (∀ k ∈ Icc 1 n, ∫ ω, ω k ^ 2 ∂P r = 2 / ((r + k) * (r + k + 1))) :=
  ⟨fun k _ => measurable_pi_apply k, fun k _ => memLp_eval r k,
    fun _ hk => (moments r hr (mem_Icc.1 hk).1).1, fun _ hk => (moments r hr (mem_Icc.1 hk).1).2⟩

-- A nonnegative weight of the start keeps every `r + k` nonzero.
private lemma ne_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : ∀ k ∈ Icc 1 n, r + k ≠ 0 :=
  fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.1 hk).1
    linarith

-- The start and the observations.
private def x : ℕ → ℝ
  | 0 => 10
  | 1 => 1
  | 2 => 2
  | _ => 6

-- The variance of the estimate after `n` steps, for the weight `r`.
private lemma var_eq (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : r + n ≠ 0) :
    Var[estimate x (fun k ω => ω k) n; P r] = weightedVar r x n / (r + n + 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := hyps r hr n
  exact (variance_estimate (ne_zero_of_nonneg hr n) hn (indep r) h0 h1 h2 h3 x).2

/-! ### The weight `r = 0` -/

-- After one step the estimate has variance `0`.
example : Var[estimate x (fun k ω => ω k) 1; P 0] = 0 := by
  rw [var_eq 0 le_rfl 1 (by norm_num)]
  norm_num [weightedVar, weightedMean, x]

-- After two steps the variance is `1/12`.
example : Var[estimate x (fun k ω => ω k) 2; P 0] = 1 / 12 := by
  rw [var_eq 0 le_rfl 2 (by norm_num)]
  norm_num [weightedVar, weightedMean, x, sum_Icc_succ_top]

-- After three steps the mean is `3` and the variance `7/6`.
example : ∫ ω, estimate x (fun k ω => ω k) 3 ω ∂P 0 = 3 ∧
    Var[estimate x (fun k ω => ω k) 3; P 0] = 7 / 6 := by
  obtain ⟨h0, h1, h2, -⟩ := hyps 0 le_rfl 3
  refine ⟨?_, ?_⟩
  · rw [integral_estimate (ne_zero_of_nonneg le_rfl 3) (by norm_num) (indep 0) h0
      (fun k hk => (h1 k hk).integrable one_le_two) h2 x]
    norm_num [weightedMean, x, sum_Icc_succ_top]
  · rw [var_eq 0 le_rfl 3 (by norm_num)]
    norm_num [weightedVar, weightedMean, x, sum_Icc_succ_top]

/-! ### The weight `r = 1` -/

-- After three steps the mean is `19/4` and the variance `203/80`.
example : ∫ ω, estimate x (fun k ω => ω k) 3 ω ∂P 1 = 19 / 4 ∧
    Var[estimate x (fun k ω => ω k) 3; P 1] = 203 / 80 := by
  obtain ⟨h0, h1, h2, -⟩ := hyps 1 zero_le_one 3
  refine ⟨?_, ?_⟩
  · rw [integral_estimate (ne_zero_of_nonneg zero_le_one 3) (by norm_num) (indep 1) h0
      (fun k hk => (h1 k hk).integrable one_le_two) h2 x]
    norm_num [weightedMean, x, sum_Icc_succ_top]
  · rw [var_eq 1 zero_le_one 3 (by norm_num)]
    norm_num [weightedVar, weightedMean, x, sum_Icc_succ_top]

/-! ### Dirichlet weights -/

-- Under the flat Dirichlet law on two weights, the average of `0` and `1` has the mean `1/2`
-- and the variance `1/12`.
example : ∫ θ, ∑ i : Fin 2, θ i * ![0, 1] i ∂dirichletMeasure (fun _ : Fin 2 => (1 : ℝ)) = 1 / 2 ∧
    Var[fun θ => ∑ i : Fin 2, θ i * ![0, 1] i; dirichletMeasure (fun _ : Fin 2 => (1 : ℝ))] =
      1 / 12 := by
  obtain ⟨-, hm, hv⟩ := dirichlet_average_moments (fun _ : Fin 2 => one_pos) (![0, 1] : Fin 2 → ℝ)
  refine ⟨hm.trans ?_, hv.trans ?_⟩ <;> simp [Fin.sum_univ_two]; norm_num

-- For `r = 1` the estimate after three steps has the mean and the variance of the average of
-- `10, 1, 2, 6` under the Dirichlet weights of parameters `1, 1, 1, 1`.
example : ∫ ω, estimate x (fun k ω => ω k) 3 ω ∂P 1 =
      ∫ θ, ∑ i : Fin 4, θ i * x i
        ∂dirichletMeasure (fun i : Fin 4 => if (i : ℕ) = 0 then (1 : ℝ) else 1) ∧
    Var[estimate x (fun k ω => ω k) 3; P 1] = Var[fun θ => ∑ i : Fin 4, θ i * x i;
      dirichletMeasure (fun i : Fin 4 => if (i : ℕ) = 0 then (1 : ℝ) else 1)] := by
  obtain ⟨h0, h1, h2, h3⟩ := hyps 1 zero_le_one 3
  exact (moments_estimate_eq_dirichlet (indep 1) h0 h1 x).1 1 one_pos h2 h3

/-! ### A negative weight of the start -/

-- Deterministic steps `1 / (r + k)`.
private noncomputable def detP (r : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun k : ℕ => Measure.dirac (1 / (r + k))

private instance (r : ℝ) : IsProbabilityMeasure (detP r) := by
  unfold detP; infer_instance

-- For `r = -1/2` the mean after two steps is still the weighted mean, `-4/3`.
example : ∫ ω, estimate x (fun k ω => ω k) 2 ω ∂detP (-1 / 2) = -4 / 3 := by
  have hind : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) (detP (-1 / 2)) :=
    iIndepFun_infinitePi (P := fun k : ℕ => Measure.dirac (1 / ((-1 / 2 : ℝ) + k)))
      (X := fun _ => id) fun _ => measurable_id
  have hint : ∀ k : ℕ, ∫ ω, ω k ∂detP (-1 / 2) = 1 / ((-1 / 2 : ℝ) + k) := fun k => by
    have e : ∫ ω, ω k ∂detP (-1 / 2) = ∫ y, y ∂Measure.dirac (1 / ((-1 / 2 : ℝ) + k)) := by
      rw [← Measure.infinitePi_map_eval (fun k : ℕ => Measure.dirac (1 / ((-1 / 2 : ℝ) + k))) k,
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_id (α := ℝ)).aestronglyMeasurable]
      rfl
    rw [e, integral_dirac]
  have hmem : ∀ k : ℕ, Integrable (fun ω : ℕ → ℝ => ω k) (detP (-1 / 2)) := fun k => by
    have h : Integrable (fun y : ℝ => y) (Measure.dirac (1 / ((-1 / 2 : ℝ) + k))) :=
      integrable_dirac (by simp)
    exact (measurePreserving_eval_infinitePi
      (fun k : ℕ => Measure.dirac (1 / ((-1 / 2 : ℝ) + k))) k).integrable_comp_of_integrable h
  rw [integral_estimate (r := -1 / 2) (fun k hk => ?_) (by norm_num) hind
    (fun k _ => measurable_pi_apply k) (fun k _ => hmem k) (fun k _ => hint k) x]
  · norm_num [weightedMean, x, sum_Icc_succ_top]
  · rcases mem_Icc.1 hk with ⟨h1, h2⟩
    interval_cases k <;> norm_num

/-! ### Equal observations -/

-- With equal observations and `r = 0` there is no spread.
example : Var[estimate (fun _ => 7) (fun k ω => ω k) 3; P 0] = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := hyps 0 le_rfl 3
  rw [(variance_estimate (ne_zero_of_nonneg le_rfl 3) (by norm_num) (indep 0) h0 h1 h2 h3 _).2]
  norm_num [weightedVar, weightedMean, sum_Icc_succ_top]

/-! ### Uncorrelated observations -/

-- A fair coin.
private noncomputable def fair : Measure Bool := uniformOn Set.univ

private instance : IsProbabilityMeasure fair := by
  unfold fair; infer_instance

-- Two fair coins.
private noncomputable def Q : Measure (Bool × Bool) := fair.prod fair

private instance : IsProbabilityMeasure Q := by
  unfold Q; infer_instance

private lemma integral_fair (g : Bool → ℝ) : ∫ b, g b ∂fair = (g true + g false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [fair, measureReal_def, uniformOn_univ, Measure.count_singleton]
  norm_num
  ring

private lemma integral_Q (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂Q = (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [Q, integral_prod f Integrable.of_finite]
  simp only [integral_fair]
  ring

-- The value of a coin.
private def coin (b : Bool) : ℝ := if b then 1 else 0

-- The observations: the start `5`, then the two coins.
private def X : ℕ → Bool × Bool → ℝ
  | 0 => fun _ => 5
  | 1 => fun ω => coin ω.1
  | _ => fun ω => coin ω.2

-- Two uncorrelated observations of mean `1/2` and variance `1/4`: the mean variance is `1/24`.
example : ∫ ω', Var[estimate (fun i => X i ω') (fun k ω => ω k) 2; P 0] ∂Q = 1 / 24 := by
  obtain ⟨h0, h1, h2, h3⟩ := hyps 0 le_rfl 2
  have h2' : ∀ k ∈ Icc 1 2, ∫ ω, ω k ∂P 0 = 1 / (k : ℝ) := fun k hk => by
    rw [h2 k hk, zero_add]
  have h3' : ∀ k ∈ Icc 1 2, ∫ ω, ω k ^ 2 ∂P 0 = 2 / ((k : ℝ) * (k + 1)) := fun k hk => by
    rw [h3 k hk, zero_add]
  have hX : ∀ i ∈ Icc 1 2, MemLp (X i) 2 Q := fun _ _ => MemLp.of_discrete
  have hmean : ∀ i ∈ Icc 1 2, ∫ ω', X i ω' ∂Q = 1 / 2 := fun i hi => by
    rcases mem_Icc.1 hi with ⟨hi1, hi2⟩
    interval_cases i <;> rw [integral_Q] <;> norm_num [X, coin]
  have hcov : ∀ i ∈ Icc 1 2, ∀ j ∈ Icc 1 2,
      cov[X i, X j; Q] = if i = j then (1 / 2 : ℝ) ^ 2 else 0 := fun i hi j hj => by
    rw [covariance_eq_sub (hX i hi) (hX j hj), hmean i hi, hmean j hj]
    rcases mem_Icc.1 hi with ⟨hi1, hi2⟩
    rcases mem_Icc.1 hj with ⟨hj1, hj2⟩
    interval_cases i <;> interval_cases j <;> rw [integral_Q] <;> norm_num [X, coin]
  rw [integral_variance_estimate (indep 0) h0 h1 h2' h3' (by norm_num) hX hmean hcov]
  norm_num

/-! ### The step laws -/

-- The Beta law with parameters `1` and `1` has the mean `1/2` and the mean square `1/3`.
example : ∫ y, y ∂betaMeasure 1 (2 - 1) = 1 / 2 ∧
    ∫ y, y ^ 2 ∂betaMeasure 1 (2 - 1) = 2 / (2 * (2 + 1)) :=
  (step_laws 2).1 (by norm_num)

-- For `a = 1` the two-point law is the point mass at `1`.
example : ∃ p : unitInterval, (p : ℝ) = 1 ∧
    ∫ y, y ∂bernoulliMeasure (2 / (1 + 1) : ℝ) 0 p = 1 / 1 := by
  obtain ⟨p, hp, h1, -⟩ := (step_laws 1).2 le_rfl
  exact ⟨p, by rw [hp]; norm_num, h1⟩

end MathlibExt.Probability.RandomAveragingStepsTests
