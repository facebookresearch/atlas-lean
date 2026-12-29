/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.VaradhanIntegralLemma
public import MathlibExt.Probability.WeightLaw

/-!
# Hill coefficients of multisite binding

A macromolecule has `N` binding (or phosphorylation) sites. A configuration is the `Finset` of
occupied sites, so `n.card` is the number `|n|` of occupied sites. Weights `μ n ≥ 0` and a ligand
concentration `v` give the measure `π_v(n) = μ n v^|n| / Z(v)` (`bindingLaw`; a probability
measure when `v > 0` and the weights are not all zero), the response `f(v) = ∫ a(|n|/N) dπ_v` of
an activity function `a` (`response`), its limit `f(∞)` at infinity (`responseAtInfinity`) and the
Hill coefficient `η_H(v) = v (d/dv) ln (f(v) / (f(∞) - f(v)))` (`hillCoefficient`).

## Main definitions

* `partitionFunction`, `bindingLaw`, `response`, `responseAtInfinity`, `hillCoefficient`,
  `maxOccupancy` (the largest occupied level `k*`).
* `tiltedLaw`: the measure `μ_p(n) = μ n p^|n| (1 - p)^(N - |n|) / Z_p` of sharp-threshold
  theory.
* `IsMonotonicLaw`: monotonic measures on configurations.
* Unfolding lemmas `partitionFunction_def`, `response_def`, `responseAtInfinity_def`,
  `hillCoefficient_def`, `maxOccupancy_def` and `isMonotonicLaw_iff` (`bindingLaw` and `tiltedLaw`
  are abbreviations).

## Main results

* `hillCoefficient_eq_covariance`: for weights not all zero and any activity function,
  `f(v) → a(k*/N)` at infinity and, at every `v > 0` with `0 < f(v) < f(∞)`,
  `η_H(v) = N Cov_π(a(|n|/N), |n|/N) a(k*/N) / (f(v) (a(k*/N) - f(v)))`.
* `hillCoefficient_le_variance`: for weights not all zero and an activity that is non-negative
  and nondecreasing on `[0, 1]`, at every `v > 0` with `0 < f(v) < f(∞)`,
  `η_H(v) ≤ N a(k*/N) √Var_π(|n|/N) / √(f(v) (a(k*/N) - f(v)))`; if moreover the response is
  half-maximal, `2 f(v) = f(∞)`, then `η_H(v) ≤ 2N √Var_π(|n|/N)`.
* `hillCoefficient_div_of_tendsto_occupancy`: at a fixed `v > 0`, for an activity that is
  non-negative, continuous and strictly increasing on `[0, 1]`, along a sequence of systems
  (weights not all zero for each `N`) with `k*/N → κ` whose occupied fraction converges in law to
  finitely many point masses with positive weights, `η_H(v)/N → 0` for a single point mass
  strictly between `0` and `κ`, and `η_H(v)/N` has a positive limit for two or more point masses.
* `hillCoefficient_div_tendsto_zero_of_largeDeviation`: at a fixed `v > 0`, for an activity that is
  non-negative, continuous and strictly increasing on `[0, 1]`, along a sequence of systems
  (weights not all zero for each `N`) with `k*/N → κ` whose occupied fraction satisfies the upper
  bound of a large deviation principle with the rate equal to
  `I(x) = ∫₀ˣ ln r − min_{[0,1]} ∫₀^· ln r` on `[0, 1]` (`ln r` integrable on `[0, 1]`) and to `∞`
  outside, where `I` attains its minimum over `[0, 1]` at a unique point strictly between `0` and
  `κ`, `η_H(v)/N → 0`.
* `tiltedLaw_eq_bindingLaw`: for `p < 1`, `μ_p` is the binding law at `v = p / (1 - p)`.
* `tiltedLaw_real_mem_eq`: under a transitive group of permutations of the sites that leaves the
  weights invariant, for `0 ≤ p ≤ 1` the measure `μ_p` gives the configurations with site `i`
  occupied the same mass for every site `i`.

## Implementation notes

The weights take values in `ℝ≥0`. The laws are finite sums of point masses whose masses are
truncated at `0`, which matters only for negative concentrations, and division by zero gives
`0`.

The occupancy theorems take the limiting behaviour of the occupied fraction as a hypothesis: weak
convergence to finitely many point masses in `hillCoefficient_div_of_tendsto_occupancy`, and the
upper bound of a large deviation principle in
`hillCoefficient_div_tendsto_zero_of_largeDeviation`. Conditions on birth and death rates that
would imply these hypotheses are not stated here. The sharp threshold theorem for monotonic laws
is stated in `WantedExt.Biology.Biochemistry.MultisiteSharpThresholdWanted`.

## References

* [M. Dougoud, C. Mazza and L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for
  multisite systems*][dougoud2016ultrasensitivity] (not read; unverified)
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Biochemistry.MultisiteHillCoefficient

variable {N : ℕ}

/-- **Partition function of multisite binding.** A macromolecule has $N$ binding sites; a
configuration is the set $n$ of occupied sites (site $i$ is occupied, $n_i = 1$, exactly when
$i \in n$), and $|n|$ is the number of occupied sites. For weights $\mu(n) \ge 0$ and a real ligand
concentration $v$, the partition function is

$$Z(v) = \sum_n \mu(n)\, v^{|n|},$$

the sum running over all $2^N$ configurations.

Source: introduced here, for the normalizing constant $Z(v)$ of [M. Dougoud, C. Mazza and
L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for multisite systems* (§1, (1),
p. 2)][dougoud2016ultrasensitivity] (not read; unverified), which is defined there for
concentrations $v > 0$. -/
noncomputable def partitionFunction (μ : Finset (Fin N) → ℝ≥0) (v : ℝ) : ℝ :=
  ∑ n, (μ n : ℝ) * v ^ n.card

/-- **Law of a multisite binding configuration.** A macromolecule has $N$ binding sites; a
configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. For weights
$\mu(n) \ge 0$ and a real ligand concentration $v$, this is the measure on configurations that gives
each configuration $n$ the mass

$$\pi_v(n) = \frac{\mu(n)\, v^{|n|}}{Z(v)}, \qquad Z(v) = \sum_m \mu(m)\, v^{|m|},$$

where a negative value of $\pi_v(n)$ is replaced by $0$, and every mass is $0$ when $Z(v) = 0$
(division by zero is read as $0$).

Source: introduced here, for the law $\pi$ of [M. Dougoud, C. Mazza and L. Vinckenbosch,
*Ultrasensitivity and sharp threshold theorems for multisite systems* (§1, (1),
p. 2)][dougoud2016ultrasensitivity] (not read; unverified), which is defined there for
concentrations $v > 0$. -/
noncomputable abbrev bindingLaw (μ : Finset (Fin N) → ℝ≥0) (v : ℝ) : Measure (Finset (Fin N)) :=
  MathlibExt.Probability.weightLaw fun n => (μ n : ℝ) * v ^ n.card / partitionFunction μ v

/-- **Response of multisite binding.** A macromolecule has $N$ binding sites; a configuration is
the set $n$ of occupied sites, with $|n|$ occupied sites. For weights $\mu(n) \ge 0$, an activity
function $a$ and a real ligand concentration $v$, the response $f(v)$ is the integral of
$a(|n|/N)$ with respect to the measure $\pi_v$ that gives each configuration $n$ the mass
$\mu(n)\, v^{|n|} / Z(v)$, where $Z(v) = \sum_m \mu(m)\, v^{|m|}$; a negative mass is replaced by
$0$, every mass is $0$ when $Z(v) = 0$, and $|n|/N$ is read as $0$ when $N = 0$.

Source: introduced here, for the activity $f(v) = \langle a(|n|/N) \rangle_\pi$ of [M. Dougoud,
C. Mazza and L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for multisite systems*
(§1, (2), p. 2)][dougoud2016ultrasensitivity] (not read; unverified), which is defined there for
concentrations $v > 0$ and a non-negative increasing activity $a$ on $[0, 1]$. -/
noncomputable def response (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ n, a (n.card / N) ∂bindingLaw μ v

/-- **Saturated response of multisite binding.** A macromolecule has $N$ binding sites; a
configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. For weights
$\mu(n) \ge 0$ and an activity function $a$, let $f(v)$ be the integral of $a(|n|/N)$ with respect
to the measure giving each configuration $n$ the mass $\mu(n)\, v^{|n|} / Z(v)$, where
$Z(v) = \sum_m \mu(m)\, v^{|m|}$ (a negative mass is replaced by $0$, every mass is $0$ when
$Z(v) = 0$, and $|n|/N$ is read as $0$ when $N = 0$). The saturated response $f(\infty)$ is the
limit of $f(v)$ as $v \to \infty$; when $f$ has no limit at infinity, its value is unspecified.

Source: introduced here, for $f(\infty)$ in the Hill coefficient of [M. Dougoud, C. Mazza and
L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for multisite systems* (§1, (5),
p. 3)][dougoud2016ultrasensitivity] (not read; unverified), where it is the limit of the activity of
a non-negative increasing activity function. -/
noncomputable def responseAtInfinity (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ) : ℝ :=
  limUnder atTop (response μ a)

/-- **Hill coefficient of multisite binding.** A macromolecule has $N$ binding sites; a
configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. For weights
$\mu(n) \ge 0$, an activity function $a$ and a real ligand concentration $v$, let $f(w)$ be the
integral of $a(|n|/N)$ with respect to the measure giving each configuration $n$ the mass
$\mu(n)\, w^{|n|} / Z(w)$, where $Z(w) = \sum_m \mu(m)\, w^{|m|}$ (a negative mass is replaced by
$0$, every mass is $0$ when $Z(w) = 0$, and $|n|/N$ is read as $0$ when $N = 0$), and let
$f(\infty)$ be the limit of $f$ at infinity (unspecified when there is none). The Hill coefficient
is

$$\eta_H(v) = v\, \frac{d}{dv} \ln \frac{f(v)}{f(\infty) - f(v)},$$

where $\ln x$ is read as $\ln |x|$ and $\ln 0$ as $0$, division by zero gives $0$, and the
derivative is read as $0$ where the function is not differentiable.

Source: introduced here, for the Hill coefficient $\eta_H(v)$ of [M. Dougoud, C. Mazza and
L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for multisite systems* (§1, (5),
p. 3)][dougoud2016ultrasensitivity] (not read; unverified), which is defined there for
concentrations $v > 0$. -/
noncomputable def hillCoefficient (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * deriv (fun w => Real.log (response μ a w / (responseAtInfinity μ a - response μ a w))) v

/-- **Largest occupied level of multisite binding.** A macromolecule has $N$ binding sites; a
configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. For weights
$\mu(n) \ge 0$, the largest occupied level $k^*$ is the largest $|n|$ over the configurations $n$
with $\mu(n) > 0$, and $k^* = 0$ when every weight is $0$.

Source: introduced here, for $k^*$ in Theorem 1 of [M. Dougoud, C. Mazza and L. Vinckenbosch,
*Ultrasensitivity and sharp threshold theorems for multisite systems* (Theorem 1,
p. 3)][dougoud2016ultrasensitivity] (not read; unverified), which is defined there as the largest
$k$ such that some configuration with $k$ occupied sites has positive weight. -/
noncomputable def maxOccupancy (μ : Finset (Fin N) → ℝ≥0) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter fun n => 0 < μ n).sup Finset.card

/-! ### Unfolding lemmas -/

-- Unfolding lemma for `partitionFunction`.
theorem partitionFunction_def (μ : Finset (Fin N) → ℝ≥0) (v : ℝ) :
    partitionFunction μ v = ∑ n, (μ n : ℝ) * v ^ n.card := by
  unfold partitionFunction; rfl

-- Unfolding lemma for `response`.
theorem response_def (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ) (v : ℝ) :
    response μ a v = ∫ n, a (n.card / N) ∂bindingLaw μ v := by
  unfold response; rfl

-- Unfolding lemma for `responseAtInfinity`.
theorem responseAtInfinity_def (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ) :
    responseAtInfinity μ a = limUnder atTop (response μ a) := by
  unfold responseAtInfinity; rfl

-- Unfolding lemma for `hillCoefficient`.
theorem hillCoefficient_def (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ) (v : ℝ) :
    hillCoefficient μ a v =
      v * deriv (fun w => Real.log (response μ a w / (responseAtInfinity μ a - response μ a w)))
        v := by
  unfold hillCoefficient; rfl

-- Unfolding lemma for `maxOccupancy`.
theorem maxOccupancy_def (μ : Finset (Fin N) → ℝ≥0) :
    maxOccupancy μ = ((Finset.univ : Finset (Finset (Fin N))).filter fun n => 0 < μ n).sup
      Finset.card := by
  unfold maxOccupancy; rfl

/-! ### Finite-sum forms -/

section FiniteSums

variable (μ : Finset (Fin N) → ℝ≥0)

private lemma partitionFunction_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ partitionFunction μ v :=
  Finset.sum_nonneg fun n _ => mul_nonneg (μ n).2 (pow_nonneg hv _)

private lemma partitionFunction_pos (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) :
    0 < partitionFunction μ v := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hμ
  refine Finset.sum_pos' (fun n _ => mul_nonneg (μ n).2 (pow_nonneg hv.le _))
    ⟨m, Finset.mem_univ _, mul_pos ?_ (pow_pos hv _)⟩
  exact_mod_cast pos_iff_ne_zero.2 hm

/-- The masses of the law at concentration `v`. -/
private noncomputable abbrev mass (v : ℝ) (n : Finset (Fin N)) : ℝ :=
  (μ n : ℝ) * v ^ n.card / partitionFunction μ v

private lemma mass_nonneg {v : ℝ} (hv : 0 ≤ v) (n : Finset (Fin N)) : 0 ≤ mass μ v n :=
  div_nonneg (mul_nonneg (μ n).2 (pow_nonneg hv _)) (partitionFunction_nonneg μ hv)

private lemma sum_mass (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) : ∑ n, mass μ v n = 1 := by
  rw [← Finset.sum_div]
  exact div_self (partitionFunction_pos μ hμ hv).ne'

private lemma integral_bindingLaw {v : ℝ} (hv : 0 ≤ v) (g : Finset (Fin N) → ℝ) :
    ∫ n, g n ∂bindingLaw μ v = ∑ n, mass μ v n * g n :=
  MathlibExt.Probability.integral_weightLaw _ (mass_nonneg μ hv) g

private lemma bindingLaw_real_eq_sum {v : ℝ} (hv : 0 ≤ v) (s : Set (Finset (Fin N))) :
    (bindingLaw μ v).real s = ∑ n, mass μ v n * s.indicator 1 n := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet s)]
  exact integral_bindingLaw μ hv _

private lemma response_eq_sum (a : ℝ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    response μ a v = ∑ n, mass μ v n * a (n.card / N) :=
  integral_bindingLaw μ hv _

private lemma isProbabilityMeasure_bindingLaw (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) :
    IsProbabilityMeasure (bindingLaw μ v) :=
  MathlibExt.Probability.isProbabilityMeasure_weightLaw _ (mass_nonneg μ hv.le) (sum_mass μ hμ hv)

private lemma covariance_bindingLaw (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v)
    (A X : Finset (Fin N) → ℝ) :
    covariance A X (bindingLaw μ v) =
      ∑ n, mass μ v n * (A n * X n) -
        (∑ n, mass μ v n * A n) * ∑ n, mass μ v n * X n := by
  have := isProbabilityMeasure_bindingLaw μ hμ hv
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete, integral_bindingLaw μ hv.le,
    integral_bindingLaw μ hv.le A, integral_bindingLaw μ hv.le X]
  rfl

end FiniteSums


/-! ### The derivative of the response -/

section Derivative

variable (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ)

/-- The numerator of the response: `∑ₙ μ(n) w^{|n|} a(|n|/N)`. -/
private noncomputable def numer (w : ℝ) : ℝ := ∑ n, (μ n : ℝ) * w ^ n.card * a (n.card / N)

private lemma response_eq_div {w : ℝ} (hw : 0 ≤ w) :
    response μ a w = numer μ a w / partitionFunction μ w := by
  rw [response_eq_sum μ a hw, numer, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mass]
  ring

private lemma mul_pow_pred_eq (v : ℝ) (k : ℕ) : v * (k * v ^ (k - 1)) = k * v ^ k := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- The derivative of the partition function. -/
private noncomputable def derivZ (v : ℝ) : ℝ := ∑ n, (μ n : ℝ) * (n.card * v ^ (n.card - 1))

/-- The derivative of the numerator of the response. -/
private noncomputable def derivNumer (v : ℝ) : ℝ :=
  ∑ n, (μ n : ℝ) * (n.card * v ^ (n.card - 1)) * a (n.card / N)

private lemma hasDerivAt_partitionFunction (v : ℝ) :
    HasDerivAt (partitionFunction μ) (derivZ μ v) v := by
  have h := HasDerivAt.sum (u := Finset.univ) (A := fun n w => (μ n : ℝ) * w ^ n.card)
    (fun n _ => (hasDerivAt_pow n.card v).const_mul (μ n : ℝ))
  convert h using 1
  · ext w
    simp [partitionFunction]
  · simp [derivZ]

private lemma hasDerivAt_numer (v : ℝ) : HasDerivAt (numer μ a) (derivNumer μ a v) v := by
  have h := HasDerivAt.sum (u := Finset.univ)
    (A := fun n w => (μ n : ℝ) * w ^ n.card * a (n.card / N))
    (fun n _ => ((hasDerivAt_pow n.card v).const_mul (μ n : ℝ)).mul_const (a (n.card / N)))
  convert h using 1
  · ext w
    simp [numer]
  · simp [derivNumer]

private lemma quotient_rule_identity (v Z Z' P P' : ℝ) (hZ : Z ≠ 0) :
    v * ((P' * Z - P * Z') / Z ^ 2) = v * P' / Z - P / Z * (v * Z' / Z) := by
  field_simp

/-- `v f'(v)` is the covariance of `a(|n|/N)` and `|n|` under the law at `v`. -/
private lemma hasDerivAt_response (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) :
    ∃ f', HasDerivAt (response μ a) f' v ∧
      v * f' = ∑ n, mass μ v n * (n.card * a (n.card / N)) -
        (∑ n, mass μ v n * a (n.card / N)) * ∑ n, mass μ v n * n.card := by
  have hZpos : 0 < partitionFunction μ v := partitionFunction_pos μ hμ hv
  have hdiv := (hasDerivAt_numer μ a v).div (hasDerivAt_partitionFunction μ v) hZpos.ne'
  have hev : response μ a =ᶠ[𝓝 v] fun w => numer μ a w / partitionFunction μ w := by
    filter_upwards [lt_mem_nhds hv] with w hw
    exact response_eq_div μ a hw.le
  refine ⟨_, hdiv.congr_of_eventuallyEq hev, ?_⟩
  have hvP' : v * derivNumer μ a v =
      ∑ n, (μ n : ℝ) * v ^ n.card * (n.card * a (n.card / N)) := by
    rw [derivNumer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have := mul_pow_pred_eq v n.card
    linear_combination (μ n : ℝ) * a (n.card / N) * this
  have hvZ' : v * derivZ μ v = ∑ n, (μ n : ℝ) * v ^ n.card * n.card := by
    rw [derivZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have := mul_pow_pred_eq v n.card
    linear_combination (μ n : ℝ) * this
  have h1 : ∑ n, mass μ v n * (n.card * a (n.card / N)) =
      v * derivNumer μ a v / partitionFunction μ v := by
    rw [hvP', Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mass]
    ring
  have h2 : ∑ n, mass μ v n * a (n.card / N) = numer μ a v / partitionFunction μ v := by
    rw [numer, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mass]
    ring
  have h3 : ∑ n, mass μ v n * (n.card : ℝ) = v * derivZ μ v / partitionFunction μ v := by
    rw [hvZ', Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mass]
    ring
  rw [h1, h2, h3]
  exact quotient_rule_identity _ _ _ _ _ hZpos.ne'

/-- `N` times the covariance of `a(|n|/N)` and `|n|/N`, as a finite sum. -/
private lemma natCast_mul_covariance (hμ : μ ≠ 0) {v : ℝ} (hv : 0 < v) :
    N * covariance (fun n : Finset (Fin N) => a (n.card / N)) (fun n => (n.card : ℝ) / N)
        (bindingLaw μ v) =
      ∑ n, mass μ v n * (n.card * a (n.card / N)) -
        (∑ n, mass μ v n * a (n.card / N)) * ∑ n, mass μ v n * n.card := by
  rw [covariance_bindingLaw μ hμ hv]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hcard : ∀ n : Finset (Fin 0), (n.card : ℝ) = 0 := fun n => by
      simp [Finset.eq_empty_of_isEmpty n]
    simp [hcard]
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hA : (N : ℝ) * ∑ n, mass μ v n * (a (n.card / N) * ((n.card : ℝ) / N)) =
        ∑ n, mass μ v n * (n.card * a (n.card / N)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    have hX : (N : ℝ) * ∑ n, mass μ v n * ((n.card : ℝ) / N) = ∑ n, mass μ v n * n.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp
    rw [mul_sub, hA, ← hX]
    ring

end Derivative

/-! ### The response at infinity -/

section Infinity

variable (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ)

private lemma exists_maxOccupancy (hμ : μ ≠ 0) :
    ∃ m, 0 < μ m ∧ m.card = maxOccupancy μ := by
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hμ
  have hne : ((Finset.univ : Finset (Finset (Fin N))).filter fun n => 0 < μ n).Nonempty :=
    ⟨m, by simpa [pos_iff_ne_zero] using hm⟩
  obtain ⟨m', hm', hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨m', (Finset.mem_filter.1 hm').2, by rw [maxOccupancy, hsup]⟩

private lemma card_le_maxOccupancy {n : Finset (Fin N)} (hn : 0 < μ n) :
    n.card ≤ maxOccupancy μ :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)

private lemma tendsto_mass_zero (hμ : μ ≠ 0) {n : Finset (Fin N)}
    (hn : n.card < maxOccupancy μ) : Tendsto (fun v => mass μ v n) atTop (𝓝 0) := by
  obtain ⟨m, hm, hmK⟩ := exists_maxOccupancy μ hμ
  have hm' : (0 : ℝ) < μ m := by exact_mod_cast hm
  have hupper : Tendsto
      (fun v : ℝ => (μ n : ℝ) / μ m * (v ^ (maxOccupancy μ - n.card))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (α := ℝ) (Nat.sub_pos_of_lt hn).ne').inv_tendsto_atTop
    simpa using this.const_mul ((μ n : ℝ) / μ m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with v hv using mass_nonneg μ hv n
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have hZ : (μ m : ℝ) * v ^ maxOccupancy μ ≤ partitionFunction μ v := by
      rw [← hmK]
      exact Finset.single_le_sum (f := fun n => (μ n : ℝ) * v ^ n.card)
        (fun n _ => mul_nonneg (μ n).2 (pow_nonneg hv.le _)) (Finset.mem_univ m)
    have hpos : 0 < (μ m : ℝ) * v ^ maxOccupancy μ := mul_pos hm' (pow_pos hv _)
    have hpow : v ^ maxOccupancy μ = v ^ n.card * v ^ (maxOccupancy μ - n.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hn.le]
    simp only [mass]
    calc (μ n : ℝ) * v ^ n.card / partitionFunction μ v
        ≤ (μ n : ℝ) * v ^ n.card / ((μ m : ℝ) * v ^ maxOccupancy μ) :=
          div_le_div_of_nonneg_left (G₀ := ℝ) (mul_nonneg (μ n).2 (pow_nonneg hv.le _)) hpos hZ
      _ = (μ n : ℝ) / μ m * (v ^ (maxOccupancy μ - n.card))⁻¹ := by
          rw [hpow]
          field_simp

/-- The response tends to `a(k*/N)` at infinity. -/
private lemma tendsto_response (hμ : μ ≠ 0) :
    Tendsto (response μ a) atTop (𝓝 (a (maxOccupancy μ / N))) := by
  have hterm : ∀ n : Finset (Fin N), Tendsto
      (fun v => mass μ v n * (a (n.card / N) - a (maxOccupancy μ / N))) atTop (𝓝 0) := by
    intro n
    by_cases hμn : μ n = 0
    · simp [mass, hμn]
    · rcases (card_le_maxOccupancy μ (pos_iff_ne_zero.2 hμn)).lt_or_eq with hlt | heq
      · simpa using
          (tendsto_mass_zero μ hμ hlt).mul_const (a (n.card / N) - a (maxOccupancy μ / N))
      · simp [heq]
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Finset (Fin N))) fun n _ => hterm n
  rw [Finset.sum_const_zero] at hsum
  have := hsum.const_add (a (maxOccupancy μ / N))
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  rw [response_eq_sum μ a hv.le]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mass μ hμ hv, one_mul]
  ring

private lemma responseAtInfinity_eq (hμ : μ ≠ 0) :
    responseAtInfinity μ a = a (maxOccupancy μ / N) :=
  (tendsto_response μ a hμ).limUnder_eq

end Infinity

/-! ### The covariance formula -/

section Covariance

variable (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ)

/-- **Hill coefficient of multisite binding as a covariance.** A macromolecule has $N$ binding
sites; a configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. Take weights
$\mu(n) \ge 0$, not all zero, and any real activity function $a$. For a concentration $w$ let
$\pi_w$ be the measure giving each configuration $n$ the mass $\mu(n)\, w^{|n|} / Z(w)$, where
$Z(w) = \sum_m \mu(m)\, w^{|m|}$ (a negative mass is replaced by $0$, and every mass is $0$ when
$Z(w) = 0$), let $f(w)$ be the integral of $a(|n|/N)$ with respect to $\pi_w$, let $f(\infty)$ be
the limit of $f$ at infinity, let
$\eta_H(v) = v\, \frac{d}{dv} \ln \frac{f(v)}{f(\infty) - f(v)}$ be the Hill coefficient, and let
$k^*$ be the largest $|n|$ with $\mu(n) > 0$; here $|n|/N$ is read as $0$ when $N = 0$. Then
$f(w) \to a(k^*/N)$ as $w \to \infty$, $f(\infty) = a(k^*/N)$, and at every concentration $v > 0$
with $0 < f(v) < f(\infty)$,

$$\eta_H(v) = N\, \frac{\operatorname{Cov}_{\pi_v}\big(a(|n|/N),\, |n|/N\big)\, a(k^*/N)}
{f(v)\, \big(a(k^*/N) - f(v)\big)},$$

where $\operatorname{Cov}_{\pi_v}$ is the covariance with respect to $\pi_v$.

Source: [M. Dougoud, C. Mazza and L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems
for multisite systems* (Theorem 1, (6), p. 3)][dougoud2016ultrasensitivity] (not read; unverified),
stated there for a non-negative increasing activity $a$ on $[0, 1]$. -/
theorem hillCoefficient_eq_covariance (hμ : μ ≠ 0) :
    Tendsto (response μ a) atTop (𝓝 (a (maxOccupancy μ / N))) ∧
      responseAtInfinity μ a = a (maxOccupancy μ / N) ∧
      ∀ v : ℝ, 0 < v → 0 < response μ a v → response μ a v < responseAtInfinity μ a →
        hillCoefficient μ a v =
          N * covariance (fun n : Finset (Fin N) => a (n.card / N)) (fun n => (n.card : ℝ) / N)
              (bindingLaw μ v) * a (maxOccupancy μ / N) /
            (response μ a v * (a (maxOccupancy μ / N) - response μ a v)) := by
  have hinf := responseAtInfinity_eq μ a hμ
  refine ⟨tendsto_response μ a hμ, hinf, fun v hv hf0 hf1 => ?_⟩
  obtain ⟨f', hf', hvf'⟩ := hasDerivAt_response μ a hμ hv
  have hL : 0 < responseAtInfinity μ a - response μ a v := sub_pos.2 hf1
  have hh : HasDerivAt (fun w => response μ a w / (responseAtInfinity μ a - response μ a w))
      ((f' * (responseAtInfinity μ a - response μ a v) - response μ a v * (0 - f')) /
        (responseAtInfinity μ a - response μ a v) ^ 2) v :=
    hf'.div ((hasDerivAt_const v (responseAtInfinity μ a)).sub hf') hL.ne'
  have hlog : HasDerivAt
      (fun w => Real.log (response μ a w / (responseAtInfinity μ a - response μ a w)))
      ((f' * (responseAtInfinity μ a - response μ a v) - response μ a v * (0 - f')) /
        (responseAtInfinity μ a - response μ a v) ^ 2 /
          (response μ a v / (responseAtInfinity μ a - response μ a v))) v :=
    hh.log (div_pos hf0 hL).ne'
  have hf0' := hf0.ne'
  have hL' := hL.ne'
  unfold hillCoefficient
  rw [hlog.deriv, ← hinf, natCast_mul_covariance μ a hμ hv, ← hvf']
  field_simp
  ring

private lemma natCast_ne_zero_of_response (hμ : μ ≠ 0) {v : ℝ}
    (hf1 : response μ a v < responseAtInfinity μ a) (hv : 0 < v) : N ≠ 0 := by
  rintro rfl
  rw [responseAtInfinity_eq μ a hμ, response_eq_sum μ a hv.le] at hf1
  simp only [Nat.cast_zero, div_zero] at hf1
  rw [← Finset.sum_mul, sum_mass μ hμ hv, one_mul] at hf1
  exact lt_irrefl _ hf1

end Covariance

/-! ### A variance bound -/

section VarianceBound

variable (μ : Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ)

private lemma card_div_mem_Icc (n : Finset (Fin N)) : (n.card : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact_mod_cast (Finset.card_le_univ n).trans (Fintype.card_fin N).le

private lemma maxOccupancy_div_mem_Icc : (maxOccupancy μ : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  have : maxOccupancy μ ≤ N := Finset.sup_le fun n _ =>
    (Finset.card_le_univ n).trans (Fintype.card_fin N).le
  exact_mod_cast this

private lemma activity_le_top (ha : MonotoneOn a (Set.Icc 0 1)) {n : Finset (Fin N)}
    (hn : 0 < μ n) : a (n.card / N) ≤ a (maxOccupancy μ / N) :=
  ha (card_div_mem_Icc n) (maxOccupancy_div_mem_Icc μ)
    (div_le_div_of_nonneg_right (by exact_mod_cast card_le_maxOccupancy μ hn) (Nat.cast_nonneg _))

/-- **Variance bound for the Hill coefficient of multisite binding.** A macromolecule has $N$
binding sites; a configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. Take
weights $\mu(n) \ge 0$, not all zero, and an activity function $a$ that is non-negative and
nondecreasing on $[0, 1]$. For a concentration $w$ let $\pi_w$ be the measure giving each
configuration $n$ the mass $\mu(n)\, w^{|n|} / Z(w)$, where $Z(w) = \sum_m \mu(m)\, w^{|m|}$ (a
negative mass is replaced by $0$, and every mass is $0$ when $Z(w) = 0$), let $f(w)$ be the
integral of $a(|n|/N)$ with respect to $\pi_w$, let $f(\infty)$ be the limit of $f$ at infinity,
let
$\eta_H(v) = v\, \frac{d}{dv} \ln \frac{f(v)}{f(\infty) - f(v)}$ be the Hill coefficient, and let
$k^*$ be the largest $|n|$ with $\mu(n) > 0$. At every concentration $v > 0$ with
$0 < f(v) < f(\infty)$, writing $\operatorname{Var}_{\pi_v}$ for the variance with respect to
$\pi_v$,

$$\eta_H(v) \le \frac{N\, a(k^*/N)\, \sqrt{\operatorname{Var}_{\pi_v}(|n|/N)}}
{\sqrt{f(v)\, \big(a(k^*/N) - f(v)\big)}}.$$

If moreover the response is half-maximal, $2 f(v) = f(\infty)$, then
$\eta_H(v) \le 2N \sqrt{\operatorname{Var}_{\pi_v}(|n|/N)}$, and $\eta_H(v) \ge cN$ for some
$c \ge 0$ implies $\operatorname{Var}_{\pi_v}(|n|/N) \ge c^2/4$.

Source: derived here. -/
theorem hillCoefficient_le_variance (hμ : μ ≠ 0) (ha0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a x)
    (ha : MonotoneOn a (Set.Icc 0 1)) {v : ℝ} (hv : 0 < v) (hf0 : 0 < response μ a v)
    (hf1 : response μ a v < responseAtInfinity μ a) :
    hillCoefficient μ a v ≤
        N * a (maxOccupancy μ / N) *
            √(variance (fun n : Finset (Fin N) => (n.card : ℝ) / N) (bindingLaw μ v)) /
          √(response μ a v * (a (maxOccupancy μ / N) - response μ a v)) ∧
      (2 * response μ a v = responseAtInfinity μ a →
        hillCoefficient μ a v ≤
          2 * N * √(variance (fun n : Finset (Fin N) => (n.card : ℝ) / N) (bindingLaw μ v))) ∧
      (∀ c : ℝ, 0 ≤ c → 2 * response μ a v = responseAtInfinity μ a →
        c * N ≤ hillCoefficient μ a v →
          c ^ 2 / 4 ≤ variance (fun n : Finset (Fin N) => (n.card : ℝ) / N) (bindingLaw μ v)) := by
  obtain ⟨-, hinf, hform⟩ := hillCoefficient_eq_covariance μ a hμ
  have hη := hform v hv hf0 hf1
  have hN : N ≠ 0 := natCast_ne_zero_of_response μ a hμ hf1 hv
  set A : Finset (Fin N) → ℝ := fun n => a (n.card / N) with hAdef
  set X : Finset (Fin N) → ℝ := fun n => (n.card : ℝ) / N with hXdef
  set π := mass μ v
  set top := a (maxOccupancy μ / N) with htop
  set f := response μ a v with hf
  have hπ0 : ∀ n, 0 ≤ π n := mass_nonneg μ hv.le
  rw [hinf] at hf1
  have hD : 0 < f * (top - f) := mul_pos hf0 (sub_pos.2 hf1)
  -- covariance and variances as finite sums
  obtain ⟨C, hCeq⟩ : ∃ C, covariance A X (bindingLaw μ v) = C := ⟨_, rfl⟩
  obtain ⟨VX, hVXeq⟩ : ∃ VX, variance X (bindingLaw μ v) = VX := ⟨_, rfl⟩
  have hC : C = ∑ n, π n * ((A n - ∑ m, π m * A m) * (X n - ∑ m, π m * X m)) := by
    rw [← hCeq, covariance, integral_bindingLaw μ hv.le, integral_bindingLaw μ hv.le A,
      integral_bindingLaw μ hv.le X]
  have hVX : VX = ∑ n, π n * (X n - ∑ m, π m * X m) ^ 2 := by
    rw [← hVXeq, variance_eq_integral Measurable.of_discrete.aemeasurable,
      integral_bindingLaw μ hv.le, integral_bindingLaw μ hv.le X]
  rw [hCeq] at hη
  rw [hVXeq]
  have hprob := isProbabilityMeasure_bindingLaw μ hμ hv
  obtain ⟨VA, hVAeq⟩ : ∃ VA, variance A (bindingLaw μ v) = VA := ⟨_, rfl⟩
  have hVA : VA = ∑ n, π n * (A n - ∑ m, π m * A m) ^ 2 := by
    rw [← hVAeq, variance_eq_integral Measurable.of_discrete.aemeasurable,
      integral_bindingLaw μ hv.le, integral_bindingLaw μ hv.le A]
  have hVA0 : 0 ≤ VA := hVAeq ▸ variance_nonneg _ _
  have hVX0 : 0 ≤ VX := hVXeq ▸ variance_nonneg _ _
  -- Cauchy–Schwarz
  have hCS : C ^ 2 ≤ VA * VX := by
    rw [hC, hVX, hVA]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun n _ => mul_nonneg (hπ0 n) (sq_nonneg _)) (fun n _ => mul_nonneg (hπ0 n) (sq_nonneg _))
      fun n _ => le_of_eq (by ring)
  -- the variance of the activity (Bhatia–Davis)
  have hae : ∀ᵐ n ∂bindingLaw μ v, A n ∈ Set.Icc 0 top := by
    rw [ae_iff_of_countable]
    intro n hn
    have hμn : μ n ≠ 0 := by
      intro h0
      refine hn ((measureReal_eq_zero_iff).1 ?_)
      rw [MathlibExt.Probability.measureReal_weightLaw_singleton (mass_nonneg μ hv.le)]
      simp [mass, h0]
    exact ⟨ha0 _ (card_div_mem_Icc n), activity_le_top μ a ha (pos_iff_ne_zero.2 hμn)⟩
  have hVAle : VA ≤ f * (top - f) := by
    have h : variance A (bindingLaw μ v) ≤ (top - f) * (f - 0) :=
      variance_le_sub_mul_sub hae Measurable.of_discrete.aemeasurable
    rw [hVAeq] at h
    linarith [h, show (top - f) * (f - 0) = f * (top - f) by ring]
  have hCle : C ≤ √(f * (top - f)) * √VX := by
    calc C ≤ |C| := le_abs_self C
      _ ≤ √(VA * VX) := Real.abs_le_sqrt hCS
      _ = √VA * √VX := Real.sqrt_mul hVA0 VX
      _ ≤ √(f * (top - f)) * √VX :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVAle) (Real.sqrt_nonneg _)
  have htop0 : 0 ≤ top := (hf0.trans hf1).le
  have hNtop : 0 ≤ (N : ℝ) * top := mul_nonneg (Nat.cast_nonneg _) htop0
  have hsD := Real.mul_self_sqrt hD.le
  have hsDpos : 0 < √(f * (top - f)) := Real.sqrt_pos.2 hD
  have main : hillCoefficient μ a v ≤ N * top * √VX / √(f * (top - f)) := by
    rw [hη, div_le_div_iff₀ hD hsDpos]
    have h1 : C * √(f * (top - f)) ≤ √VX * (f * (top - f)) := by
      calc C * √(f * (top - f)) ≤ (√(f * (top - f)) * √VX) * √(f * (top - f)) :=
            mul_le_mul_of_nonneg_right hCle hsDpos.le
        _ = √VX * (√(f * (top - f)) * √(f * (top - f))) := by ring
        _ = √VX * (f * (top - f)) := by rw [hsD]
    have h2 := mul_le_mul_of_nonneg_left h1 hNtop
    calc (N : ℝ) * C * top * √(f * (top - f)) = (N * top) * (C * √(f * (top - f))) := by ring
      _ ≤ (N * top) * (√VX * (f * (top - f))) := h2
      _ = N * top * √VX * (f * (top - f)) := by ring
  have half : 2 * f = responseAtInfinity μ a → hillCoefficient μ a v ≤ 2 * N * √VX := by
    intro h2f
    rw [hinf] at h2f
    have hsq : √(f * (top - f)) = f := by
      rw [← h2f, show f * (2 * f - f) = f ^ 2 by ring, Real.sqrt_sq hf0.le]
    calc hillCoefficient μ a v ≤ N * top * √VX / √(f * (top - f)) := main
      _ = 2 * N * √VX := by
          rw [hsq, ← h2f]
          field_simp
  refine ⟨main, half, fun c hc h2f hcη => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hle := hcη.trans (half h2f)
  have hc2 : c ≤ 2 * √VX := by
    have h' : c * N ≤ (2 * √VX) * N := by linarith [hle]
    exact le_of_mul_le_mul_right h' hNpos
  have hsVX := Real.sq_sqrt hVX0
  nlinarith [mul_le_mul hc2 hc2 hc (by positivity : (0 : ℝ) ≤ 2 * √VX)]

end VarianceBound

/-! ### Concentration of the occupancy and the order of the Hill coefficient -/

section Concentration

variable (μ : (N : ℕ) → Finset (Fin N) → ℝ≥0) (a : ℝ → ℝ)

/-- The mean of `g(|n|/N)` under the law at concentration `v` of the system with `N` sites. -/
private noncomputable abbrev occMean (v : ℝ) (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∫ n, g ((n.card : ℝ) / N) ∂bindingLaw (μ N) v

private lemma covariance_eq_occMean (hμ : ∀ N, μ N ≠ 0) {v : ℝ} (hv : 0 < v) (N : ℕ) :
    covariance (fun n : Finset (Fin N) => a (n.card / N)) (fun n => (n.card : ℝ) / N)
        (bindingLaw (μ N) v) =
      occMean μ v (fun x => a x * x) N - occMean μ v a N * occMean μ v id N := by
  rw [covariance_bindingLaw (μ N) (hμ N) hv, occMean, occMean,
    occMean, integral_bindingLaw (μ N) hv.le, integral_bindingLaw (μ N) hv.le,
    integral_bindingLaw (μ N) hv.le]
  rfl

/-- The general limit: if the means of `a(|n|/N)`, `|n|/N` and `a(|n|/N) |n|/N` converge and
`a(k*/N)` converges, with the limit response strictly between `0` and the limit of
`a(k*/N)`, then `η_H(v)/N` converges to the limiting covariance formula. -/
private lemma tendsto_hillCoefficient_div (hμ : ∀ N, μ N ≠ 0) {v : ℝ} (hv : 0 < v)
    {Lai La Li top : ℝ}
    (hai : Tendsto (occMean μ v fun x => a x * x) atTop (𝓝 Lai))
    (ha : Tendsto (occMean μ v a) atTop (𝓝 La)) (hi : Tendsto (occMean μ v id) atTop (𝓝 Li))
    (htop : Tendsto (fun N => a (maxOccupancy (μ N) / N)) atTop (𝓝 top))
    (h0 : 0 < La) (h1 : La < top) :
    Tendsto (fun N => hillCoefficient (μ N) a v / N) atTop
      (𝓝 ((Lai - La * Li) * top / (La * (top - La)))) := by
  have hlim : Tendsto (fun N => (occMean μ v (fun x => a x * x) N -
      occMean μ v a N * occMean μ v id N) * a (maxOccupancy (μ N) / N) /
        (occMean μ v a N * (a (maxOccupancy (μ N) / N) - occMean μ v a N))) atTop
      (𝓝 ((Lai - La * Li) * top / (La * (top - La)))) :=
    ((hai.sub (ha.mul hi)).mul htop).div (ha.mul (htop.sub ha))
      (mul_pos h0 (sub_pos.2 h1)).ne'
  refine hlim.congr' ?_
  have hev0 : ∀ᶠ N in atTop, 0 < occMean μ v a N := ha.eventually (lt_mem_nhds h0)
  have hev1 : ∀ᶠ N in atTop, occMean μ v a N < a (maxOccupancy (μ N) / N) :=
    (ha.sub htop).eventually (gt_mem_nhds (sub_neg.2 h1)) |>.mono fun N h => sub_neg.1 h
  filter_upwards [hev0, hev1, eventually_ne_atTop 0] with N h0N h1N hN
  have hresp : response (μ N) a v = occMean μ v a N := rfl
  obtain ⟨-, hinf, hform⟩ := hillCoefficient_eq_covariance (μ N) a (hμ N)
  rw [← hresp] at h0N h1N
  rw [hform v hv h0N (hinf ▸ h1N), covariance_eq_occMean μ a hμ hv N, hresp]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp

private lemma occMean_eq_zero_of_support {v : ℝ} (hv : 0 < v) (g : ℝ → ℝ)
    (N : ℕ) (hg : ∀ n : Finset (Fin N), 0 < μ N n → g ((n.card : ℝ) / N) = 0) :
    occMean μ v g N = 0 := by
  rw [occMean, integral_bindingLaw (μ N) hv.le]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hμn : μ N n = 0
  · simp [mass, hμn]
  · rw [hg n (pos_iff_ne_zero.2 hμn), mul_zero]

/-- **Order of the Hill coefficient of multisite binding from the limiting occupancy.** For each
$N$, a macromolecule has $N$ binding sites, a configuration is the set $n$ of occupied sites, with
$|n|$ occupied sites, and $\mu_N(n) \ge 0$ are weights, not all zero. Fix a concentration $v > 0$
and an activity function $a$ that is non-negative, continuous and strictly increasing on
$[0, 1]$. Let $\pi_N$ be the measure giving each configuration $n$ the mass
$\mu_N(n)\, v^{|n|} / Z_N(v)$, where $Z_N(v) = \sum_m \mu_N(m)\, v^{|m|}$, let $k^*_N$ be the
largest $|n|$ with $\mu_N(n) > 0$, and let $\eta_{H,N}(v)$ be the Hill coefficient
$v\, \frac{d}{dv} \ln \frac{f_N(v)}{f_N(\infty) - f_N(v)}$, where $f_N(w)$ is the integral of
$a(|n|/N)$ with respect to the corresponding measure at concentration $w$ and $f_N(\infty)$ its
limit at infinity. Suppose that $k^*_N/N \to \kappa$ and that the occupied fraction $|n|/N$
converges in law to $\sum_{x \in S} c_x \delta_x$ for a finite set $S$ of reals and weights
$c_x > 0$: the integral of $g(|n|/N)$ with respect to $\pi_N$ tends to $\sum_{x \in S} c_x\, g(x)$
for every continuous $g$. Then:

1. if $S = \{x_1\}$ with $0 < x_1 < \kappa$, then $\eta_{H,N}(v)/N \to 0$;
2. if $S$ has at least two points, then $\eta_{H,N}(v)/N$ converges to a positive limit.

Source: derived here, along the lines of the proof of Theorem 5 in [M. Dougoud, C. Mazza and
L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for multisite systems* (Appendix B,
pp. 24–25)][dougoud2016ultrasensitivity] (not read; unverified), which derives both conclusions from
the weak convergence of the stationary laws of the occupied fraction. -/
theorem hillCoefficient_div_of_tendsto_occupancy (hμ : ∀ N, μ N ≠ 0)
    (ha0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a x) (ha : StrictMonoOn a (Set.Icc 0 1))
    (hac : ContinuousOn a (Set.Icc 0 1)) {v : ℝ} (hv : 0 < v) {κ : ℝ}
    (hκ : Tendsto (fun N => (maxOccupancy (μ N) : ℝ) / N) atTop (𝓝 κ))
    (S : Finset ℝ) (c : ℝ → ℝ) (hc : ∀ x ∈ S, 0 < c x)
    (hweak : ∀ g : ℝ → ℝ, Continuous g → Tendsto
      (fun N => ∫ n, g ((n.card : ℝ) / N) ∂bindingLaw (μ N) v) atTop (𝓝 (∑ x ∈ S, c x * g x))) :
    (∀ x₁ : ℝ, S = {x₁} → 0 < x₁ → x₁ < κ →
        Tendsto (fun N => hillCoefficient (μ N) a v / N) atTop (𝓝 0)) ∧
      (1 < S.card → ∃ ℓ : ℝ, 0 < ℓ ∧
        Tendsto (fun N => hillCoefficient (μ N) a v / N) atTop (𝓝 ℓ)) := by
  have hweak' : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (occMean μ v g) atTop (𝓝 (∑ x ∈ S, c x * g x)) := hweak
  -- the occupancy fraction lies in `[0, 1]`
  have hmem : ∀ N (n : Finset (Fin N)), (n.card : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    fun N n => card_div_mem_Icc n
  have hκmem : κ ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall fun N => maxOccupancy_div_mem_Icc (μ N))
  -- the weights sum to one
  have hc1 : ∑ x ∈ S, c x = 1 := by
    have h1 := hweak' (fun _ => 1) continuous_const
    have h2 : occMean μ v (fun _ => 1) = fun _ => 1 := by
      funext N
      rw [occMean, integral_bindingLaw (μ N) hv.le]
      simpa using sum_mass (μ N) (hμ N) hv
    rw [h2] at h1
    simpa using tendsto_nhds_unique h1 tendsto_const_nhds
  -- the atoms lie in `[0, κ]`
  have hatom0 : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    by_contra hneg
    push Not at hneg
    have h1 := hweak' (fun y => max 0 (-y)) (by fun_prop)
    have h2 : occMean μ v (fun y => max 0 (-y)) = fun _ => 0 := by
      funext N
      refine occMean_eq_zero_of_support μ hv _ N fun n _ => ?_
      simp [(hmem N n).1]
    rw [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    have h4 : c x * max 0 (-x) ≤ ∑ y ∈ S, c y * max 0 (-y) :=
      Finset.single_le_sum (f := fun y => c y * max 0 (-y))
        (fun y hy => mul_nonneg (hc y hy).le (le_max_left _ _)) hx
    rw [h3] at h4
    nlinarith [hc x hx, le_max_right (0 : ℝ) (-x)]
  have hatomκ : ∀ x ∈ S, x ≤ κ := by
    intro x hx
    by_contra hgt
    push Not at hgt
    set δ := (x - κ) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    have h1 := hweak' (fun y => max 0 (y - (κ + δ))) (by fun_prop)
    have h2 : occMean μ v (fun y => max 0 (y - (κ + δ))) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hκ.eventually (gt_mem_nhds (by linarith : κ < κ + δ))] with N hN
      refine occMean_eq_zero_of_support μ hv _ N fun n hn => ?_
      have hle : (n.card : ℝ) / N ≤ maxOccupancy (μ N) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_maxOccupancy (μ N) hn)
          (Nat.cast_nonneg _)
      simp only [max_eq_left_iff, tsub_le_iff_right, zero_add]
      linarith
    have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    have h4 : c x * max 0 (x - (κ + δ)) ≤ ∑ y ∈ S, c y * max 0 (y - (κ + δ)) :=
      Finset.single_le_sum (f := fun y => c y * max 0 (y - (κ + δ)))
        (fun y hy => mul_nonneg (hc y hy).le (le_max_left _ _)) hx
    rw [h3] at h4
    have h5 : x - (κ + δ) ≤ max 0 (x - (κ + δ)) := le_max_right _ _
    nlinarith [hc x hx]
  have hatom : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hatom0 x hx, (hatomκ x hx).trans hκmem.2⟩
  -- a continuous extension of the activity
  set clamp : ℝ → ℝ := fun x => max 0 (min 1 x) with hclamp
  have hclampc : Continuous clamp := by fun_prop
  have hclampmem : ∀ x, clamp x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclampid : ∀ x ∈ Set.Icc (0 : ℝ) 1, clamp x = x := fun x hx => by
    simp [hclamp, min_eq_right hx.2, max_eq_right hx.1]
  set ã : ℝ → ℝ := a ∘ clamp with hãdef
  have hãc : Continuous ã := hac.comp_continuous hclampc hclampmem
  have hãeq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ã x = a x := fun x hx => by
    simp [hãdef, hclampid x hx]
  have hocc : ∀ g₁ g₂ : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, g₁ x = g₂ x) →
      occMean μ v g₁ = occMean μ v g₂ := fun g₁ g₂ h => by
    funext N
    simp only [occMean]
    congr 1
    funext n
    exact h _ (hmem N n)
  have hsum_eq : ∀ g₁ g₂ : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, g₁ x = g₂ x) →
      ∑ x ∈ S, c x * g₁ x = ∑ x ∈ S, c x * g₂ x := fun g₁ g₂ h =>
    Finset.sum_congr rfl fun x hx => by rw [h x (hatom x hx)]
  have hla : Tendsto (occMean μ v a) atTop (𝓝 (∑ x ∈ S, c x * a x)) := by
    rw [← hocc ã a hãeq, ← hsum_eq ã a hãeq]
    exact hweak' ã hãc
  have hlai : Tendsto (occMean μ v fun x => a x * x) atTop (𝓝 (∑ x ∈ S, c x * (a x * x))) := by
    have he : ∀ x ∈ Set.Icc (0 : ℝ) 1, ã x * x = a x * x := fun x hx => by rw [hãeq x hx]
    rw [← hocc _ _ he, ← hsum_eq _ _ he]
    exact hweak' (fun x => ã x * x) (hãc.mul continuous_id)
  have hli : Tendsto (occMean μ v id) atTop (𝓝 (∑ x ∈ S, c x * x)) :=
    hweak' id continuous_id
  have htop : Tendsto (fun N => a (maxOccupancy (μ N) / N)) atTop (𝓝 (a κ)) :=
    (hac κ hκmem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hκ, Eventually.of_forall fun N => maxOccupancy_div_mem_Icc (μ N)⟩)
  refine ⟨fun x₁ hS hx₁ hx₁κ => ?_, fun hcard => ?_⟩
  · -- a single atom
    subst hS
    have hc1' : c x₁ = 1 := by simpa using hc1
    have hx₁mem := hatom x₁ (Finset.mem_singleton_self x₁)
    have h0 : 0 < a x₁ :=
      (ha0 0 ⟨le_rfl, zero_le_one⟩).trans_lt (ha ⟨le_rfl, zero_le_one⟩ hx₁mem hx₁)
    have h1 : a x₁ < a κ := ha hx₁mem hκmem hx₁κ
    have hlim := tendsto_hillCoefficient_div μ a hμ hv hlai hla hli htop
      (by simpa [hc1'] using h0) (by simpa [hc1'] using h1)
    simpa [hc1'] using hlim
  · -- at least two atoms
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hcard
    set La := ∑ z ∈ S, c z * a z with hLa
    set Li := ∑ z ∈ S, c z * z with hLi
    set Lai := ∑ z ∈ S, c z * (a z * z) with hLai
    -- the limiting covariance is positive
    have hdouble : ∑ z ∈ S, ∑ w ∈ S, c z * c w * ((a z - a w) * (z - w)) =
        2 * (Lai - La * Li) := by
      have key : ∀ z w, c z * c w * ((a z - a w) * (z - w)) =
          c z * (a z * z) * c w + c w * (a w * w) * c z - c z * a z * (c w * w) -
            c w * a w * (c z * z) := fun z w => by ring
      simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hc1]
      rw [hLa, hLi, hLai]
      ring
    have hterm : ∀ z ∈ S, ∀ w ∈ S, 0 ≤ c z * c w * ((a z - a w) * (z - w)) := by
      intro z hz w hw
      refine mul_nonneg (mul_nonneg (hc z hz).le (hc w hw).le) ?_
      rcases le_total z w with hzw | hwz
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.2 (ha.monotoneOn (hatom z hz) (hatom w hw) hzw)) (sub_nonpos.2 hzw)
      · exact mul_nonneg (sub_nonneg.2 (ha.monotoneOn (hatom w hw) (hatom z hz) hwz))
          (sub_nonneg.2 hwz)
    have hxypos : 0 < c x * c y * ((a x - a y) * (x - y)) := by
      refine mul_pos (mul_pos (hc x hx) (hc y hy)) ?_
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (ha (hatom x hx) (hatom y hy) hlt))
          (sub_neg.2 hlt)
      · exact mul_pos (sub_pos.2 (ha (hatom y hy) (hatom x hx) hlt)) (sub_pos.2 hlt)
    have hcov : 0 < Lai - La * Li := by
      have hinner : c x * c y * ((a x - a y) * (x - y)) ≤
          ∑ w ∈ S, c x * c w * ((a x - a w) * (x - w)) :=
        Finset.single_le_sum (f := fun w => c x * c w * ((a x - a w) * (x - w)))
          (fun w hw => hterm x hx w hw) hy
      have houter : ∑ w ∈ S, c x * c w * ((a x - a w) * (x - w)) ≤
          ∑ z ∈ S, ∑ w ∈ S, c z * c w * ((a z - a w) * (z - w)) :=
        Finset.single_le_sum (f := fun z => ∑ w ∈ S, c z * c w * ((a z - a w) * (z - w)))
          (fun z hz => Finset.sum_nonneg fun w hw => hterm z hz w hw) hx
      linarith
    -- the limiting response lies strictly between `0` and `a κ`
    have hLa0 : 0 < La := by
      obtain ⟨z, hz, hzpos⟩ : ∃ z ∈ S, 0 < z := by
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · exact ⟨y, hy, (hatom0 x hx).trans_lt hlt⟩
        · exact ⟨x, hx, (hatom0 y hy).trans_lt hlt⟩
      have haz : 0 < a z :=
        (ha0 0 ⟨le_rfl, zero_le_one⟩).trans_lt (ha ⟨le_rfl, zero_le_one⟩ (hatom z hz) hzpos)
      refine Finset.sum_pos' (fun w hw => mul_nonneg (hc w hw).le (ha0 w (hatom w hw)))
        ⟨z, hz, mul_pos (hc z hz) haz⟩
    have hLa1 : La < a κ := by
      have hlt : La < ∑ z ∈ S, c z * a κ := by
        refine Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left
          (ha.monotoneOn (hatom z hz) hκmem (hatomκ z hz)) (hc z hz).le) ?_
        obtain ⟨z, hz, hzκ⟩ : ∃ z ∈ S, z < κ := by
          rcases lt_or_gt_of_ne hxy with hlt | hlt
          · exact ⟨x, hx, hlt.trans_le (hatomκ y hy)⟩
          · exact ⟨y, hy, hlt.trans_le (hatomκ x hx)⟩
        exact ⟨z, hz, mul_lt_mul_of_pos_left (ha (hatom z hz) hκmem hzκ) (hc z hz)⟩
      rwa [← Finset.sum_mul, hc1, one_mul] at hlt
    refine ⟨(Lai - La * Li) * a κ / (La * (a κ - La)), ?_,
      tendsto_hillCoefficient_div μ a hμ hv hlai hla hli htop hLa0 hLa1⟩
    have hκpos : 0 < a κ := hLa0.trans hLa1
    exact div_pos (mul_pos hcov hκpos) (mul_pos hLa0 (sub_pos.2 hLa1))

private lemma tendsto_occMean_of_concentration (hμ : ∀ N, μ N ≠ 0) {v : ℝ} (hv : 0 < v)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hconc : ∀ ε > 0, Tendsto (fun N => (bindingLaw (μ N) v).real
      {n | ε ≤ |(n.card : ℝ) / N - x₁|}) atTop (𝓝 0))
    (g : ℝ → ℝ) (hg : Continuous g) : Tendsto (occMean μ v g) atTop (𝓝 (g x₁)) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g x‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₁ hx₁)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨ε, hε, hgε⟩ := Metric.continuous_iff.1 hg x₁ (η / 2) (half_pos hη)
  have hpos : 0 < η / (2 * (2 * B + 1)) := by positivity
  filter_upwards [(hconc ε hε).eventually (gt_mem_nhds hpos)] with N hN
  set s : Set (Finset (Fin N)) := {n | ε ≤ |(n.card : ℝ) / N - x₁|} with hs
  have hsum := sum_mass (μ N) (hμ N) hv
  have hterm : ∀ n : Finset (Fin N),
      |g ((n.card : ℝ) / N) - g x₁| ≤ η / 2 + 2 * B * s.indicator 1 n := by
    intro n
    by_cases hn : n ∈ s
    · rw [Set.indicator_of_mem hn, Pi.one_apply, mul_one]
      have h1 := hB _ (card_div_mem_Icc n)
      have h2 := hB x₁ hx₁
      rw [Real.norm_eq_abs] at h1 h2
      have h3 := abs_sub (g ((n.card : ℝ) / N)) (g x₁)
      linarith
    · rw [Set.indicator_of_notMem hn, mul_zero, add_zero]
      have hlt : |(n.card : ℝ) / N - x₁| < ε := not_le.1 hn
      have h := hgε _ (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h
      exact h.le
  have hdiff : (∑ n, mass (μ N) v n * g ((n.card : ℝ) / N)) - g x₁ =
      ∑ n, mass (μ N) v n * (g ((n.card : ℝ) / N) - g x₁) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hL : 0 ≤ (bindingLaw (μ N) v).real s := measureReal_nonneg
  have hbound : 2 * B * (bindingLaw (μ N) v).real s < η / 2 := by
    have h1 : 2 * B * (bindingLaw (μ N) v).real s ≤ 2 * B * (η / (2 * (2 * B + 1))) :=
      mul_le_mul_of_nonneg_left hN.le (by positivity)
    have h2 : 2 * B * (η / (2 * (2 * B + 1))) = η / 2 * (2 * B / (2 * B + 1)) := by
      field_simp
    have h3 : η / 2 * (2 * B / (2 * B + 1)) < η / 2 :=
      mul_lt_of_lt_one_right (half_pos hη) ((div_lt_one (by linarith)).2 (by linarith))
    linarith
  rw [Real.dist_eq, occMean, integral_bindingLaw (μ N) hv.le, hdiff]
  calc |∑ n, mass (μ N) v n * (g ((n.card : ℝ) / N) - g x₁)|
      ≤ ∑ n, |mass (μ N) v n * (g ((n.card : ℝ) / N) - g x₁)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n, mass (μ N) v n * |g ((n.card : ℝ) / N) - g x₁| := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (mass_nonneg (μ N) hv.le n)]
    _ ≤ ∑ n, mass (μ N) v n * (η / 2 + 2 * B * s.indicator 1 n) :=
        Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (hterm n) (mass_nonneg (μ N) hv.le n)
    _ = η / 2 + 2 * B * (bindingLaw (μ N) v).real s := by
        rw [bindingLaw_real_eq_sum (μ N) hv.le, Finset.mul_sum]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun n _ => by ring
    _ < η := by linarith

/-- **Hill coefficient of multisite binding of order $o(N)$ under a large deviation upper
bound.** For each $N$, a macromolecule has $N$ binding sites, a configuration is the set $n$ of
occupied sites, with $|n|$ occupied sites, and $\mu_N(n) \ge 0$ are weights, not all zero. Fix a
concentration $v > 0$ and an activity function $a$ that is non-negative, continuous and strictly
increasing on $[0, 1]$. Let $\pi_N$ be the measure giving each configuration $n$ the mass
$\mu_N(n)\, v^{|n|} / Z_N(v)$, where $Z_N(v) = \sum_m \mu_N(m)\, v^{|m|}$, let $k^*_N$ be the
largest $|n|$ with $\mu_N(n) > 0$, and let $\eta_{H,N}(v)$ be the Hill coefficient
$v\, \frac{d}{dv} \ln \frac{f_N(v)}{f_N(\infty) - f_N(v)}$, where $f_N(w)$ is the integral of
$a(|n|/N)$ with respect to the corresponding measure at concentration $w$ and $f_N(\infty)$ its
limit at infinity. Let $r$ be a real function with $\ln r$ integrable on $[0, 1]$, where $\ln x$
is read as $\ln |x|$ and $\ln 0$ as $0$, and let

$$I(x) = \int_0^x \ln r(u)\, du - \min_{y \in [0, 1]} \int_0^y \ln r(u)\, du.$$

Suppose that $k^*_N/N \to \kappa$, and that the laws $\nu_N$ of the occupied fraction $|n|/N$
under $\pi_N$ satisfy the upper bound of a large deviation principle with the rate $J$ equal to $I$
on $[0, 1]$ and to $\infty$ outside $[0, 1]$: for every closed set $C$ of reals,

$$\limsup_{N \to \infty} \frac{1}{N} \ln \nu_N(C) \le -\inf_{x \in C} J(x),$$

where here $\ln 0 = -\infty$ and the infimum over the empty set is $\infty$. If $I$ attains its
minimum over $[0, 1]$ at a unique point $x_1$, and $0 < x_1 < \kappa$, then
$\eta_{H,N}(v)/N \to 0$.

Source: derived here. The rate $I$ is that of [M. Dougoud, C. Mazza and L. Vinckenbosch,
*Ultrasensitivity and sharp threshold theorems for multisite systems* ((22), p. 7; Theorem 5,
p. 9)][dougoud2016ultrasensitivity] (not read; unverified), which states the same conclusion under
its conditions on density-dependent birth and death rates. -/
theorem hillCoefficient_div_tendsto_zero_of_largeDeviation (hμ : ∀ N, μ N ≠ 0)
    (ha0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a x) (ha : StrictMonoOn a (Set.Icc 0 1))
    (hac : ContinuousOn a (Set.Icc 0 1)) {v : ℝ} (hv : 0 < v) {κ : ℝ}
    (hκ : Tendsto (fun N => (maxOccupancy (μ N) : ℝ) / N) atTop (𝓝 κ))
    (r I : ℝ → ℝ) (hr : IntervalIntegrable (fun u => Real.log (r u)) volume 0 1)
    (hI : ∀ x, I x = (∫ u in (0 : ℝ)..x, Real.log (r u)) -
      sInf ((fun y => ∫ u in (0 : ℝ)..y, Real.log (r u)) '' Set.Icc 0 1))
    (hLDP : ∀ C : Set ℝ, IsClosed C →
      limsup (fun N : ℕ => ((N : ℕ) : EReal)⁻¹ * ENNReal.log
        ((bindingLaw (μ N) v).map (fun n : Finset (Fin N) => (n.card : ℝ) / N) C)) atTop ≤
        -(⨅ x ∈ C, ((if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (I x) else ⊤ : ℝ≥0∞) : EReal)))
    {x₁ : ℝ} (hx₁ : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x₁ → I x₁ < I y) (hx₁0 : 0 < x₁)
    (hx₁κ : x₁ < κ) :
    Tendsto (fun N => hillCoefficient (μ N) a v / N) atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun y => ∫ u in (0 : ℝ)..y, Real.log (r u) := ⟨_, rfl⟩
  have hIJ : ∀ x, I x = J x - sInf (J '' Set.Icc 0 1) := fun x => by rw [hI x, hJ]
  have hκ1 : κ ≤ 1 := le_of_tendsto' hκ fun N => (maxOccupancy_div_mem_Icc (μ N)).2
  have hx₁mem : x₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₁0.le, (hx₁κ.trans_le hκ1).le⟩
  have hJc : ContinuousOn J (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hr
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [Set.uIcc_of_le zero_le_one] at h
    rw [hJ]
    exact h
  have hIc : ContinuousOn I (Set.Icc 0 1) := by
    rw [show I = fun x => J x - sInf (J '' Set.Icc 0 1) from funext hIJ]
    exact hJc.sub continuousOn_const
  have hmin : sInf (J '' Set.Icc 0 1) = J x₁ := by
    refine le_antisymm (csInf_le (isCompact_Icc.bddBelow_image hJc) ⟨x₁, hx₁mem, rfl⟩) ?_
    refine le_csInf ⟨J x₁, x₁, hx₁mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyx : y = x₁
    · rw [hyx]
    · have h := hx₁ y hy hyx
      rw [hIJ, hIJ] at h
      linarith
  have hIpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x₁ → 0 < I y := by
    intro y hy hyx
    have h := hx₁ y hy hyx
    have h0 : I x₁ = 0 := by rw [hIJ, hmin, sub_self]
    linarith
  have hconc : ∀ ε > 0, Tendsto (fun N => (bindingLaw (μ N) v).real
      {n | ε ≤ |(n.card : ℝ) / N - x₁|}) atTop (𝓝 0) := by
    intro ε hε
    set F : Set ℝ := {x : ℝ | ε ≤ |x - x₁|} ∩ Set.Icc 0 1 with hFdef
    have hFc : IsClosed F :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter isClosed_Icc
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ x ∈ F, 2 * δ ≤ I x := by
      by_cases hK : F.Nonempty
      · obtain ⟨y₀, hy₀, hmin₀⟩ :=
          (isCompact_Icc.of_isClosed_subset hFc Set.inter_subset_right).exists_isMinOn hK
            (hIc.mono Set.inter_subset_right)
        have hy₀x : y₀ ≠ x₁ := by
          intro h
          have h' := hy₀.1
          simp only [Set.mem_ofPred_eq, h, sub_self, abs_zero] at h'
          linarith
        have hpos := hIpos y₀ hy₀.2 hy₀x
        exact ⟨I y₀ / 2, half_pos hpos, fun x hx => by
          have h : I y₀ ≤ I x := hmin₀ hx
          linarith⟩
      · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hK⟩
    have hinf : (((2 * δ : ℝ)) : EReal) ≤ ⨅ x ∈ F,
        ((if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (I x) else ⊤ : ℝ≥0∞) : EReal) := by
      refine le_iInf₂ fun x hx => ?_
      rw [ite_eq_left_iff.2 (fun h => absurd hx.2 h), EReal.coe_ennreal_ofReal]
      exact EReal.coe_le_coe_iff.2 (le_max_of_le_left (hδ x hx))
    have hlim : limsup (fun N : ℕ => ((N : ℕ) : EReal)⁻¹ * ENNReal.log
        ((bindingLaw (μ N) v).map (fun n : Finset (Fin N) => (n.card : ℝ) / N) F)) atTop <
        ((-δ : ℝ) : EReal) := by
      refine (hLDP F hFc).trans_lt ?_
      rw [EReal.coe_neg]
      exact EReal.neg_lt_neg_iff.2
        ((EReal.coe_lt_coe_iff.2 (by linarith : δ < 2 * δ)).trans_le hinf)
    have hexp : Tendsto (fun N : ℕ => Real.exp (-(N * δ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun N => measureReal_nonneg) ?_
    filter_upwards [eventually_lt_of_limsup_lt hlim, eventually_gt_atTop 0] with N hN hN0
    have h1 := (MathlibExt.Probability.VaradhanIntegralLemma.inv_mul_log_le_coe_iff hN0 _ _).1 hN.le
    rw [Measure.map_apply Measurable.of_discrete hFc.measurableSet, mul_neg] at h1
    have hset : {n : Finset (Fin N) | ε ≤ |(n.card : ℝ) / N - x₁|} =
        (fun n : Finset (Fin N) => (n.card : ℝ) / N) ⁻¹' F := by
      ext n
      exact ⟨fun h => ⟨h, card_div_mem_Icc n⟩, fun h => h.1⟩
    rw [hset, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h1
  have hweak : ∀ g : ℝ → ℝ, Continuous g → Tendsto
      (fun N => ∫ n, g ((n.card : ℝ) / N) ∂bindingLaw (μ N) v) atTop
      (𝓝 (∑ x ∈ ({x₁} : Finset ℝ), (fun _ => (1 : ℝ)) x * g x)) := by
    intro g hg
    simpa using tendsto_occMean_of_concentration μ hμ hv hx₁mem hconc g hg
  exact (hillCoefficient_div_of_tendsto_occupancy μ a hμ ha0 ha hac hv hκ {x₁} (fun _ => 1)
    (fun _ _ => one_pos) hweak).1 x₁ rfl hx₁0 hx₁κ

end Concentration

/-! ### Tilted laws -/

section Tilted

variable (μ : Finset (Fin N) → ℝ≥0)

/-- The tilted weights `μ(n) p^{|n|} (1 - p)^{N - |n|}`. -/
private noncomputable abbrev tiltedWeight (p : ℝ) (n : Finset (Fin N)) : ℝ :=
  (μ n : ℝ) * p ^ n.card * (1 - p) ^ (N - n.card)

/-- **Tilted law of multisite binding.** There are $N$ sites; a configuration is the set $n$ of
occupied sites, with $|n|$ occupied sites. For weights $\mu(n) \ge 0$ and a real $p$, this is the
measure on configurations that gives each configuration $n$ the mass

$$\mu_p(n) = \frac{\mu(n)\, p^{|n|} (1 - p)^{N - |n|}}{Z_p}, \qquad
Z_p = \sum_m \mu(m)\, p^{|m|} (1 - p)^{N - |m|},$$

where a negative value of $\mu_p(n)$ is replaced by $0$, and every mass is $0$ when $Z_p = 0$.

Source: introduced here, for the measure $\mu_p$ of [M. Dougoud, C. Mazza and L. Vinckenbosch,
*Ultrasensitivity and sharp threshold theorems for multisite systems* (§3.1, (11),
p. 4)][dougoud2016ultrasensitivity] (not read; unverified), which is defined there for a positive
probability measure $\mu$ and $0 < p < 1$. -/
noncomputable abbrev tiltedLaw (p : ℝ) : Measure (Finset (Fin N)) :=
  MathlibExt.Probability.weightLaw fun n => (μ n : ℝ) * p ^ n.card * (1 - p) ^ (N - n.card) /
    ∑ m, (μ m : ℝ) * p ^ m.card * (1 - p) ^ (N - m.card)

/-- **Tilted law of multisite binding as a binding law.** There are $N$ sites; a configuration
is the set $n$ of occupied sites, with $|n|$ occupied sites. For weights $\mu(n) \ge 0$ and every
real $p < 1$, the tilted law $\mu_p$, which gives $n$ the mass
$\mu(n)\, p^{|n|} (1 - p)^{N - |n|} / Z_p$ with $Z_p = \sum_m \mu(m)\, p^{|m|} (1 - p)^{N - |m|}$,
equals the binding law at concentration $v = p / (1 - p)$, which gives $n$ the mass
$\mu(n)\, v^{|n|} / Z(v)$ with $Z(v) = \sum_m \mu(m)\, v^{|m|}$ (in both laws a negative mass is
replaced by $0$, and every mass is $0$ when the normalizing sum is $0$).

Source: [M. Dougoud, C. Mazza and L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems
for multisite systems* (§3.1, p. 4)][dougoud2016ultrasensitivity] (not read; unverified), stated
there for a positive probability measure $\mu$ and $0 < p < 1$. -/
theorem tiltedLaw_eq_bindingLaw {p : ℝ} (hp1 : p < 1) :
    tiltedLaw μ p = bindingLaw μ (p / (1 - p)) := by
  have h1p : (1 - p) ≠ 0 := (sub_pos.2 hp1).ne'
  have key : ∀ n : Finset (Fin N), tiltedWeight μ p n =
      (1 - p) ^ N * ((μ n : ℝ) * (p / (1 - p)) ^ n.card) := by
    intro n
    have hle : n.card ≤ N := (Finset.card_le_univ n).trans (Fintype.card_fin N).le
    simp only [tiltedWeight]
    rw [div_pow, pow_sub₀ _ h1p hle]
    field_simp
  unfold tiltedLaw bindingLaw
  congr 1
  funext x
  have key' := fun n => key n
  simp only [tiltedWeight] at key'
  simp only [key', partitionFunction]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (pow_ne_zero _ h1p)]

private lemma tiltedLaw_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Set (Finset (Fin N))) :
    (tiltedLaw μ p).real s =
      ∑ n, tiltedWeight μ p n / (∑ m, tiltedWeight μ p m) * s.indicator 1 n := by
  have hw : ∀ n, 0 ≤ tiltedWeight μ p n := fun n =>
    mul_nonneg (mul_nonneg (μ n).2 (pow_nonneg hp0 _)) (pow_nonneg (sub_nonneg.2 hp1) _)
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet s)]
  exact MathlibExt.Probability.integral_weightLaw _
    (fun n => div_nonneg (hw n) (Finset.sum_nonneg fun m _ => hw m)) _

/-- **Monotonic law of multisite configurations.** There are $N$ sites; a configuration is the
set $n$ of occupied sites. A measure $\nu$ on configurations is monotonic when, for every set $J$
of sites, every event $A$ that is increasing (if $n \in A$ and $n \subseteq m$ then $m \in A$) and
depends only on which sites of $J$ are occupied, and all configurations $\xi \subseteq \eta$,

$$\nu\big(A \mid n \setminus J = \xi \setminus J\big) \le
\nu\big(A \mid n \setminus J = \eta \setminus J\big),$$

that is, the conditional mass of $A$ given the configuration outside $J$ does not decrease when
that configuration grows. Here $\nu(A \mid C) = \nu(A \cap C) / \nu(C)$, read as $0$ when
$\nu(C)$ is $0$ or infinite.

Source: introduced here, for the monotonic measures of [M. Dougoud, C. Mazza and L. Vinckenbosch,
*Ultrasensitivity and sharp threshold theorems for multisite systems* (§3.2, (15),
p. 5)][dougoud2016ultrasensitivity] (not read; unverified), which are defined there for positive
probability measures, through the conditional laws of the sites in $J$ and their increasing events.
-/
def IsMonotonicLaw (ν : Measure (Finset (Fin N))) : Prop :=
  ∀ (J : Finset (Fin N)) (A : Set (Finset (Fin N))), IsUpperSet A →
    (∀ n m : Finset (Fin N), n ∩ J = m ∩ J → (n ∈ A ↔ m ∈ A)) →
    ∀ ξ η : Finset (Fin N), ξ ⊆ η →
      ν[|{n | n \ J = ξ \ J}] A ≤ ν[|{n | n \ J = η \ J}] A

-- Unfolding lemma for `IsMonotonicLaw`.
theorem isMonotonicLaw_iff (ν : Measure (Finset (Fin N))) :
    IsMonotonicLaw ν ↔ ∀ (J : Finset (Fin N)) (A : Set (Finset (Fin N))), IsUpperSet A →
      (∀ n m : Finset (Fin N), n ∩ J = m ∩ J → (n ∈ A ↔ m ∈ A)) →
      ∀ ξ η : Finset (Fin N), ξ ⊆ η →
        ν[|{n | n \ J = ξ \ J}] A ≤ ν[|{n | n \ J = η \ J}] A := by
  unfold IsMonotonicLaw; rfl

/-- **Site occupancy of a tilted multisite law under a transitive symmetry.** There are $N$
sites; a configuration is the set $n$ of occupied sites, with $|n|$ occupied sites. Take weights
$\mu(n) \ge 0$ and a group $G$ of permutations of the sites that acts transitively (for all sites
$i, j$ some $\sigma \in G$ has $\sigma(i) = j$) and leaves the weights invariant
($\mu(\sigma(n)) = \mu(n)$ for $\sigma \in G$, where $\sigma(n)$ is the image of the set $n$).
Then for every $0 \le p \le 1$, the mass that the tilted law $\mu_p$ gives to the configurations
with site $i$ occupied is the same for every site $i$; here $\mu_p$ gives $n$ the mass
$\mu(n)\, p^{|n|} (1 - p)^{N - |n|} / Z_p$ with $Z_p = \sum_m \mu(m)\, p^{|m|} (1 - p)^{N - |m|}$
(every mass is $0$ when $Z_p = 0$).

Source: derived here. -/
theorem tiltedLaw_real_mem_eq (G : Subgroup (Equiv.Perm (Fin N)))
    (hG : ∀ i j, ∃ σ ∈ G, σ i = j) (hμG : ∀ σ ∈ G, ∀ n, μ (n.map σ.toEmbedding) = μ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i j : Fin N) :
    (tiltedLaw μ p).real {n | i ∈ n} = (tiltedLaw μ p).real {n | j ∈ n} := by
  obtain ⟨σ, hσG, hσ⟩ := hG i j
  rw [tiltedLaw_real μ p hp0 hp1, tiltedLaw_real μ p hp0 hp1]
  refine Fintype.sum_equiv σ.finsetCongr _ _ fun n => ?_
  have hw : tiltedWeight μ p (σ.finsetCongr n) = tiltedWeight μ p n := by
    simp [tiltedWeight, Equiv.finsetCongr_apply, hμG σ hσG]
  have hmem : σ.finsetCongr n ∈ {n : Finset (Fin N) | j ∈ n} ↔
      n ∈ {n : Finset (Fin N) | i ∈ n} := by
    change j ∈ σ.finsetCongr n ↔ i ∈ n
    rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv, ← hσ, Equiv.symm_apply_apply]
  rw [hw]
  congr 1
  by_cases hin : n ∈ {n : Finset (Fin N) | i ∈ n}
  · rw [Set.indicator_of_mem hin, Set.indicator_of_mem (hmem.2 hin)]
    rfl
  · rw [Set.indicator_of_notMem hin, Set.indicator_of_notMem (fun h => hin (hmem.1 h))]

end Tilted

end Domains.Biology.Biochemistry.MultisiteHillCoefficient
