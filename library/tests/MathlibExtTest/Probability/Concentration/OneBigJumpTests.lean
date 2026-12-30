/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.OneBigJump
public import MathlibExt.Probability.Concentration.Bernstein
public import MathlibExt.Probability.SubExponential
public import MathlibExt.Probability.LevyLargestSummand
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Tests for sums of heavy-tailed variables

* One variable equal to $0$, so $V = 0$: the bound with an upper bound only is $e^{-3/2}$ at
  $y = t = 1$.
* One variable bounded above by $1$ and unbounded below (a standard Gaussian set to $0$ above
  $1$): the bound with an upper bound only applies, with $V = 1$; Bernstein's inequality for
  $|X_i| \le M$ does not.
* Two independent fair signs: the bound $e^{-3/4}$ at $V = 2$, $y = 1$, $t = 2$.
* Bernstein's inequality for centred variables with $|X_i| \le M$, and the one-variable Bernstein
  inequality with the constant $\sigma^2 + b t$, both derived from the bound with an upper bound
  only, and both checked against the theorems that state them.
* The bound with a large term for one standard Gaussian, and the bound with moments of order $2$.
* The numbers of the overview: the exponent $-60/13$ and $e^{-60/13} < 1/100$.
* For two independent standard Gaussians, the probability that one of them is large is at most
  twice the probability that their sum is, from the inequality of the largest summand.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Concentration.OneBigJump

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Concentration.OneBigJump

/-- `measureReal_sum_ge_le_of_le` with one variable equal to `0`, so `V = 0`, `y = 1` and `t = 1`:
the bound is `exp (-3/2)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    P.real {_ω | (1 : ℝ) ≤ ∑ _i : Unit, (0 : ℝ)} ≤ Real.exp (-(3 / 2)) := by
  have h := measureReal_sum_ge_le_of_le (P := P) (X := fun (_ : Unit) (_ : Ω) => (0 : ℝ))
    iIndepFun.of_subsingleton (fun _ => memLp_const 0) (fun _ => by simp) (V := 0)
    (by simp) one_pos one_pos (fun _ => ae_of_all _ fun _ => zero_le_one)
  convert h using 2
  norm_num

-- A variable bounded above by `1` and unbounded below: a standard Gaussian, set to `0` above `1`.
@[nolint docBlame]
noncomputable def cutGaussian (x : ℝ) : ℝ := if x ≤ 1 then x else 0

-- The cut Gaussian is at most `1`.
private theorem cutGaussian_le (x : ℝ) : cutGaussian x ≤ 1 := by
  unfold cutGaussian
  split_ifs with h
  · exact h
  · exact zero_le_one

-- The cut Gaussian is at most the Gaussian.
private theorem cutGaussian_le_self (x : ℝ) : cutGaussian x ≤ x := by
  unfold cutGaussian
  split_ifs with h
  · exact le_rfl
  · linarith [not_le.1 h]

-- The cut Gaussian is at most the Gaussian in absolute value.
private theorem abs_cutGaussian_le (x : ℝ) : |cutGaussian x| ≤ |x| := by
  unfold cutGaussian
  split_ifs
  · exact le_rfl
  · simp

-- The cut Gaussian is measurable.
private theorem measurable_cutGaussian : Measurable cutGaussian :=
  Measurable.ite measurableSet_Iic measurable_id measurable_const

/-- The variable `cutGaussian` is not bounded below. -/
example (c : ℝ) : ∃ x, cutGaussian x < c :=
  ⟨min (c - 1) 0, by
    have h0 : min (c - 1) 0 ≤ 1 := (min_le_right _ _).trans zero_le_one
    unfold cutGaussian
    simp only [h0, ↓reduceIte]
    linarith [min_le_left (c - 1) 0]⟩

-- The second moment of a standard Gaussian.
private theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  simpa using h

/-- `measureReal_sum_ge_le_of_le` for one variable bounded above by `1` and unbounded below: a
standard Gaussian set to `0` above `1`, with `V = 1` and `t = 1/2`. -/
example : (gaussianReal 0 1).real {x | (1 / 2 : ℝ) ≤ ∑ _i : Unit, cutGaussian x} ≤
    Real.exp (-(3 / 28)) := by
  have hm : MemLp cutGaussian 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).of_le measurable_cutGaussian.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using abs_cutGaussian_le x)
  have hmean : ∫ x, cutGaussian x ∂gaussianReal 0 1 ≤ 0 := by
    have := integral_mono (hm.integrable one_le_two) (memLp_id_gaussianReal 2 |>.integrable
      one_le_two) cutGaussian_le_self
    simpa [integral_id_gaussianReal] using this
  have hsq : ∫ x, cutGaussian x ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
    rw [← integral_sq_gaussianReal]
    refine integral_mono hm.integrable_sq (memLp_id_gaussianReal 2).integrable_sq fun x => ?_
    rw [← sq_abs, ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutGaussian_le x) 2
  have h := measureReal_sum_ge_le_of_le (P := gaussianReal 0 1)
    (X := fun (_ : Unit) => cutGaussian) iIndepFun.of_subsingleton (fun _ => hm)
    (fun _ => hmean) (V := 1) (by simpa using hsq) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ => ae_of_all _ cutGaussian_le)
  convert h using 2
  norm_num

/-- `measureReal_sum_ge_le_of_le` gives `bernstein_one_sided`, Bernstein's inequality for centred
variables with `|X i| ≤ M`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {M V t : ℝ} (hM : 0 < M) (ht : 0 < t) {X : Fin n → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ i, Measurable (X i)) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M) (hvar : ∑ i, ∫ ω, (X i ω) ^ 2 ∂P ≤ V) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤ Real.exp (-(t ^ 2 / (2 * (V + M * t / 3)))) :=
  measureReal_sum_ge_le_of_le hX
    (fun i => MemLp.of_bound (hXm i).aestronglyMeasurable M (by
      filter_upwards [hbdd i] with ω hω
      rwa [Real.norm_eq_abs]))
    (fun i => (hmean i).le) hvar hM ht
    (fun i => (hbdd i).mono fun ω hω => (le_abs_self _).trans hω)

/-- The same instance through `bernstein_one_sided` itself, which also asks `V > 0`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {M V t : ℝ} (hM : 0 < M) (hV : 0 < V) (ht : 0 < t) {X : Fin n → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ i, Measurable (X i)) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ M) (hvar : ∑ i, ∫ ω, (X i ω) ^ 2 ∂P ≤ V) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤ Real.exp (-(t ^ 2 / (2 * (V + M * t / 3)))) :=
  bernstein_one_sided hM hV ht hX hXm hmean hbdd hvar

/-- `measureReal_sum_ge_le_of_le` with one variable gives `measureReal_ge_le_bernstein` for
`b > 0` and `t > 0`, whose constant `σ² + b t` is larger than `σ² + b t / 3`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {b σ t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hbX : ∀ᵐ ω ∂P, |X ω| ≤ b) (hmean : P[X] = 0) (hvar : ∫ ω, X ω ^ 2 ∂P ≤ σ ^ 2) :
    P.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (σ ^ 2 + b * t))) := by
  have hm : MemLp X 2 P := MemLp.of_bound hX.aestronglyMeasurable b (by
    filter_upwards [hbX] with ω hω
    rwa [Real.norm_eq_abs])
  have h := measureReal_sum_ge_le_of_le (P := P) (X := fun (_ : Unit) => X)
    iIndepFun.of_subsingleton (fun _ => hm) (fun _ => hmean.le) (V := σ ^ 2)
    (by simpa using hvar) hb ht (fun _ => hbX.mono fun ω hω => (le_abs_self _).trans hω)
  have hset : {ω | t ≤ ∑ _i : Unit, X ω} = {ω | t ≤ X ω} := by simp
  rw [hset] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have h1 : 0 < σ ^ 2 + b * t / 3 := by positivity
  have h2 : σ ^ 2 + b * t / 3 ≤ σ ^ 2 + b * t := by nlinarith
  rw [neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

/-- The same comparison through `measureReal_ge_le_bernstein` itself. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {b σ t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hbX : ∀ᵐ ω ∂P, |X ω| ≤ b) (hmean : P[X] = 0) (hvar : ∫ ω, X ω ^ 2 ∂P ≤ σ ^ 2) :
    P.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (σ ^ 2 + b * t))) :=
  measureReal_ge_le_bernstein hX hb hbX hmean hvar ht

/-- `measureReal_sum_ge_le_add` for one standard Gaussian, with `V = 1`, `y = 1` and `t = 2`: the
bound is `P(X > 1) + exp (-6/5)`. -/
example : (gaussianReal 0 1).real {x | (2 : ℝ) ≤ ∑ _i : Unit, x} ≤
    (gaussianReal 0 1).real {x | (1 : ℝ) < x} + Real.exp (-(6 / 5)) := by
  have h := measureReal_sum_ge_le_add (P := gaussianReal 0 1) (X := fun (_ : Unit) => id)
    iIndepFun.of_subsingleton (fun _ => memLp_id_gaussianReal 2)
    (fun _ => by simp [integral_id_gaussianReal]) (V := 1)
    (by simpa using integral_sq_gaussianReal.le) one_pos (by norm_num : (0 : ℝ) < 2)
  have e : Real.exp (-((2 : ℝ) ^ 2 / (2 * (1 + 1 * 2 / 3)))) = Real.exp (-(6 / 5)) := by
    norm_num
  rw [e] at h
  simpa using h

/-- `measureReal_sum_ge_le_of_rpow` for one standard Gaussian, with `V = 1`, `p = 2`, `t = 2` and
`u = 4`: the bound is `4 E max(X, 0)² + exp (-1)`. -/
example : (gaussianReal 0 1).real {x | (2 : ℝ) ≤ ∑ _i : Unit, x} ≤
    (∫ x, max x 0 ^ (2 : ℝ) ∂gaussianReal 0 1) * 4 + Real.exp (-1) := by
  have hint : Integrable (fun x : ℝ => max x 0 ^ (2 : ℝ)) (gaussianReal 0 1) := by
    refine (memLp_id_gaussianReal 2).integrable_sq.mono'
      ((measurable_id.max measurable_const).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
      Real.rpow_two, id]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [max_eq_left h]
  have h := measureReal_sum_ge_le_of_rpow (P := gaussianReal 0 1) (X := fun (_ : Unit) => id)
    iIndepFun.of_subsingleton (fun _ => memLp_id_gaussianReal 2)
    (fun _ => by simp [integral_id_gaussianReal]) (V := 1)
    (by simpa using integral_sq_gaussianReal.le) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4) (fun _ => hint)
  have hmax : max (Real.exp (-((2 : ℝ) ^ 2 / (4 * 1)))) (Real.exp (-(3 * 4 / 4))) =
      Real.exp (-1) := by
    rw [max_eq_left (Real.exp_le_exp.2 (by norm_num))]
    norm_num
  have hpow : (4 : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [Real.rpow_two, Real.rpow_two]
    norm_num
  simp only [Finset.univ_unique, Finset.sum_singleton, id] at h
  rw [hmax, mul_div_assoc, hpow] at h
  simpa using h

/-- A fair sign: the law with mass `1/2` at `-1` and at `1`. -/
private noncomputable def sign : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac (-1) +
  (2⁻¹ : ENNReal) • Measure.dirac 1

private instance : IsProbabilityMeasure sign :=
  ⟨by simp [sign, ENNReal.inv_two_add_inv_two]⟩

-- An integral against a fair sign.
private theorem integral_sign (f : ℝ → ℝ) : ∫ y, f y ∂sign = (f (-1) + f 1) / 2 := by
  have hi : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (by simp)
  rw [sign, integral_add_measure ((hi _).smul_measure (by simp)) ((hi _).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp
  ring

-- A fair sign is at most `1` in absolute value.
private theorem ae_abs_le_sign : ∀ᵐ y ∂sign, |y| ≤ 1 := by
  have hs : MeasurableSet {y : ℝ | |y| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [sign, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hs).2 (by norm_num)) _,
    Measure.ae_smul_measure ((ae_dirac_iff hs).2 (by norm_num)) _⟩

/-- `measureReal_sum_ge_le_of_le` for two independent fair signs, with `V = 2`, `y = 1` and `t = 2`:
the bound is `exp (-3/4)`. -/
example : (Measure.pi fun _ : Fin 2 => sign).real {x | (2 : ℝ) ≤ ∑ i, x i} ≤
    Real.exp (-(3 / 4)) := by
  have hind : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i)
      (Measure.pi fun _ : Fin 2 => sign) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hae : ∀ i : Fin 2, ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => sign), |x i| ≤ 1 := fun i =>
    (measurePreserving_eval (fun _ : Fin 2 => sign) i).quasiMeasurePreserving.ae ae_abs_le_sign
  have hm : ∀ i : Fin 2,
      MemLp (fun x : Fin 2 → ℝ => x i) 2 (Measure.pi fun _ : Fin 2 => sign) :=
    fun i => MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 (by
      filter_upwards [hae i] with x hx
      rwa [Real.norm_eq_abs])
  have hmean : ∀ i : Fin 2, ∫ x, x i ∂(Measure.pi fun _ : Fin 2 => sign) ≤ 0 := fun i => by
    have h : ∫ x, x i ∂(Measure.pi fun _ : Fin 2 => sign) = ∫ y, y ∂sign :=
      integral_comp_eval (μ := fun _ : Fin 2 => sign) (i := i) (f := fun y : ℝ => y)
        measurable_id.aestronglyMeasurable
    rw [h, integral_sign]
    norm_num
  have hsq : ∑ i : Fin 2, ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin 2 => sign) ≤ 2 := by
    have e : ∀ i : Fin 2, ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin 2 => sign) = 1 := fun i => by
      have h : ∫ x, x i ^ 2 ∂(Measure.pi fun _ : Fin 2 => sign) = ∫ y, y ^ 2 ∂sign :=
        integral_comp_eval (μ := fun _ : Fin 2 => sign) (i := i) (f := fun y : ℝ => y ^ 2)
          (measurable_id.pow_const 2).aestronglyMeasurable
      rw [h, integral_sign]
      norm_num
    simp [e]
  have h := measureReal_sum_ge_le_of_le hind hm hmean hsq one_pos (by norm_num : (0 : ℝ) < 2)
    fun i => (hae i).mono fun x hx => (le_abs_self _).trans hx
  convert h using 2
  norm_num

/-- The numbers of the overview: for `V = 1000`, `t = 200` and `y = 50` the exponent is
`-60/13`, and `exp (-60/13) < 1/100`. -/
example : -((200 : ℝ) ^ 2 / (2 * (1000 + 50 * 200 / 3))) = -(60 / 13) ∧
    Real.exp (-(60 / 13)) < 1 / 100 := by
  refine ⟨by norm_num, ?_⟩
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 60 / 13 by norm_num) 13
  have hs : (100 : ℝ) < ∑ i ∈ Finset.range 13, (60 / 13 : ℝ) ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hlt : (100 : ℝ) < Real.exp (60 / 13) := hs.trans_le h
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  exact hlt

/-- Two independent standard Gaussians: the probability that one of them is at least `t` in
absolute value is at most twice the probability that their sum is, by
`measureReal_exists_lt_abs_le_two_mul` (item 2). -/
example (t : ℝ) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real {x | ∃ i, t ≤ |x i|} ≤
      2 * (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real {x | t ≤ |∑ i, x i|} := by
  have hind : iIndepFun (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i)
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hsym : ∀ i : Fin 2, IdentDistrib (fun x : Fin 2 → ℝ => x i) (fun x => -x i)
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := fun i => by
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply i).neg.aemeasurable, ?_⟩
    have h1 := (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).map_eq
    have h2 : (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map (fun x => -x i) =
        ((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map (fun x => x i)).map
          (fun y => -y) := by
      rw [Measure.map_map (g := fun y : ℝ => -y) measurable_neg (measurable_pi_apply i)]
      rfl
    rw [h2, h1, gaussianReal_map_neg, neg_zero]
  exact (measureReal_exists_lt_abs_le_two_mul (fun i => measurable_pi_apply i) hind hsym t).2

end MathlibExtTest.Probability.Concentration.OneBigJump
