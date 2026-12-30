/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import Mathlib.Probability.Independence.Basic
import CSLibExt.MachineLearning.KLRegularizedSensitivity
import MathlibExt.Probability.FiniteProbability
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# KL-regularized optimization of a reward with an independent error

A policy is chosen to maximize the mean of a proxy reward $r + e$, the true reward $r$ plus an error
$e$, minus a penalty $\beta > 0$ times its divergence from a reference policy: it is the reference
tilted by the weight $\exp((r + e)/\beta)$. When the error is independent of the true reward under
the reference, what does the tuned policy do to the true reward?

It gives the true reward exactly the law that the policy tuned on the true reward itself gives it,
at every penalty $\beta$, and it keeps the true reward and the error independent. Its divergence
from the reference is the sum of the divergences of the policies tuned on the true reward and on the
error. Independence matters: on three responses with an error bounded by $3$ that is $3$ on a
response of true reward $0$, the mean true reward under the policy tuned on the proxy tends to $0$
as $\beta$ tends to $0$, while under the policy tuned on the true reward it tends to $1$.

* `sum_optimalPolicy_add_of_indepFun`: when the error is independent of the true reward under the
  reference, then for every real $\beta$ the tilt of the reference by $\exp((r + e)/\beta)$, the
  optimal policy for the proxy when $\beta > 0$, keeps them independent, with the laws that they
  have under the tilts by the true reward and by the error.
* `klDiv_optimalPolicy_add_of_indepFun`: under the same hypothesis, for every real $\beta$, the
  divergence from the reference of the tilt by $\exp((r + e)/\beta)$ is the sum of the divergences
  of the tilts by the true reward and by the error.
* `dependent_error_example`: on three responses with an error bounded by $3$ that depends on the
  true reward, the mean true reward under the optimal policy for the proxy tends to $0$ as
  $\beta \to 0^+$, and under the optimal policy for the true reward to $1$.

## References

* T. Kwa, D. Thomas and A. Garriga-Alonso, *Catastrophic Goodhart: regularizing RLHF with KL
  divergence does not mitigate heavy-tailed reward misspecification*, NeurIPS 2024.
-/

@[expose] public section

open MeasureTheory InformationTheory ProbabilityTheory Filter Topology

namespace Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- A function of the values of a function on a finite set agrees there with a measurable one.
private lemma exists_measurable_eq {Z : Type*} [Finite Z] (u : Z → ℝ) (f : ℝ → ℝ) :
    ∃ f' : ℝ → ℝ, Measurable f' ∧ ∀ y, f' (u y) = f (u y) := by
  classical
  have := Fintype.ofFinite Z
  refine ⟨fun t => ∑ a ∈ Finset.univ.image u, f a * Set.indicator {a} 1 t, ?_, fun y => ?_⟩
  · exact Finset.measurable_sum _ fun a _ =>
      measurable_const.mul (measurable_one.indicator (measurableSet_singleton a))
  · dsimp only
    rw [Finset.sum_eq_single (u y)]
    · simp
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_image_of_mem u (Finset.mem_univ y)) h

-- Means of products of functions of two independent functions factor.
private lemma sum_mul_of_indepFun (p : PMF Y) {u v : Y → ℝ} (h : IndepFun u v p.toMeasure)
    (f g : ℝ → ℝ) :
    ∑ y, (p y).toReal * (f (u y) * g (v y)) =
      (∑ y, (p y).toReal * f (u y)) * ∑ y, (p y).toReal * g (v y) := by
  obtain ⟨f', hf', hff⟩ := exists_measurable_eq u f
  obtain ⟨g', hg', hgg⟩ := exists_measurable_eq v g
  have hi := (h.comp hf' hg').integral_fun_mul_eq_mul_integral
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
  simp only [PMF.integral_eq_sum, smul_eq_mul, Function.comp_apply, hff, hgg] at hi
  exact hi

-- The partition function of the sum of two independent rewards is the product.
private lemma partitionFunction_add (r e : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hind : IndepFun (fun y => r (x, y)) (fun y => e (x, y)) (πref x).toMeasure) (β : ℝ) :
    partitionFunction (r + e) πref β x =
      partitionFunction r πref β x * partitionFunction e πref β x := by
  have h := sum_mul_of_indepFun (πref x) hind (fun t => Real.exp (t / β))
    (fun t => Real.exp (t / β))
  simp only [partitionFunction, Pi.add_apply, add_div, Real.exp_add]
  exact h

/-- **Under KL regularization toward a reference policy, if the error of a proxy reward is
independent of the true reward under the reference, then at every penalty $\beta > 0$ the optimal
policy for the proxy keeps the true reward and the error independent, with the laws that they have
under the optimal policies for the true reward and for the error; the exponential tilts of the
reference do so at every real $\beta$.** A policy is chosen for a proxy reward $r + e$, the sum of a
true reward $r$ and an error $e$, by maximizing its mean minus a penalty $\beta > 0$ times its
divergence from a reference policy, and the reference draws the true reward and the error
independently; since the exponential weight $\exp((r + e)/\beta)$ of a sum is the product
$\exp(r/\beta) \exp(e/\beta)$, the tilt by the error does not touch the true reward. Let $X$ be a
type of prompts, $x \in X$, $Y$ a finite set of responses, every subset of which is measurable,
$\pi_{\mathrm{ref}}$ a reference policy, which gives to each prompt a probability law on $Y$, and
$r, e : X \times Y \to \mathbb{R}$. For a reward $s$ and a real $\beta$ let
$\pi_s(y \mid x) = \pi_{\mathrm{ref}}(y \mid x) \exp(s(x, y)/\beta) / Z_s(x)$, where
$Z_s(x) = \sum_{y'} \pi_{\mathrm{ref}}(y' \mid x) \exp(s(x, y')/\beta)$; for $\beta > 0$ it is the
optimal policy of KL-regularized maximization of $s$ with penalty $\beta$. Assume that the true
reward $y \mapsto r(x, y)$ and the error $y \mapsto e(x, y)$ are independent when $y$ is drawn from
$\pi_{\mathrm{ref}}(\cdot \mid x)$. Then for every real $\beta$:

1. for all functions $F, G : \mathbb{R} \to \mathbb{R}$, the mean of $F(r(x, y))\, G(e(x, y))$ under
   $\pi_{r+e}(\cdot \mid x)$ is the product of the mean of $F(r(x, y))$ under $\pi_r(\cdot \mid x)$
   and the mean of $G(e(x, y))$ under $\pi_e(\cdot \mid x)$;
2. for every function $F : \mathbb{R} \to \mathbb{R}$, the mean of $F(r(x, y))$ under
   $\pi_{r+e}(\cdot \mid x)$ is its mean under $\pi_r(\cdot \mid x)$.

The second item is the first with $G = 1$. Since the set of responses is finite, it says that the
true reward has the same law under the two policies.

For $\beta = 0$, with $s/0 = 0$, each of these policies is the reference.

Source: in substance, for $\beta > 0$ and an error that is independent of the true reward and
light-tailed, through the same factorization of the exponential weight: T. Kwa, D. Thomas and A.
Garriga-Alonso, *Catastrophic Goodhart: regularizing RLHF with KL divergence does not mitigate
heavy-tailed reward misspecification*, NeurIPS 2024. Derived here: the form for finite sets of
responses and every real $\beta$, with its proof. -/
theorem sum_optimalPolicy_add_of_indepFun (r e : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hind : IndepFun (fun y => r (x, y)) (fun y => e (x, y)) (πref x).toMeasure) (β : ℝ) :
    (∀ F G : ℝ → ℝ,
      ∑ y, (optimalPolicy (r + e) πref β x y).toReal * (F (r (x, y)) * G (e (x, y))) =
        (∑ y, (optimalPolicy r πref β x y).toReal * F (r (x, y))) *
          ∑ y, (optimalPolicy e πref β x y).toReal * G (e (x, y))) ∧
    ∀ F : ℝ → ℝ, ∑ y, (optimalPolicy (r + e) πref β x y).toReal * F (r (x, y)) =
      ∑ y, (optimalPolicy r πref β x y).toReal * F (r (x, y)) := by
  have hjoint : ∀ F G : ℝ → ℝ,
      ∑ y, (optimalPolicy (r + e) πref β x y).toReal * (F (r (x, y)) * G (e (x, y))) =
        (∑ y, (optimalPolicy r πref β x y).toReal * F (r (x, y))) *
          ∑ y, (optimalPolicy e πref β x y).toReal * G (e (x, y)) := by
    intro F G
    simp only [optimalPolicy_toReal]
    rw [partitionFunction_add r e πref x hind β]
    set Zr := partitionFunction r πref β x
    set Ze := partitionFunction e πref β x
    have h := sum_mul_of_indepFun (πref x) hind (fun t => F t * Real.exp (t / β))
      (fun t => G t * Real.exp (t / β))
    have hl : ∀ y, (πref x y).toReal * Real.exp ((r + e) (x, y) / β) / (Zr * Ze) *
        (F (r (x, y)) * G (e (x, y))) = (πref x y).toReal * ((F (r (x, y)) *
          Real.exp (r (x, y) / β)) * (G (e (x, y)) * Real.exp (e (x, y) / β))) / (Zr * Ze) := by
      intro y
      simp only [Pi.add_apply, add_div, Real.exp_add]
      ring
    have hr : ∑ y, (πref x y).toReal * Real.exp (r (x, y) / β) / Zr * F (r (x, y)) =
        (∑ y, (πref x y).toReal * (F (r (x, y)) * Real.exp (r (x, y) / β))) / Zr := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    have he : ∑ y, (πref x y).toReal * Real.exp (e (x, y) / β) / Ze * G (e (x, y)) =
        (∑ y, (πref x y).toReal * (G (e (x, y)) * Real.exp (e (x, y) / β))) / Ze := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun y _ => hl y, ← Finset.sum_div, h, hr, he]
    ring
  refine ⟨hjoint, fun F => ?_⟩
  have h := hjoint F fun _ => 1
  simp only [mul_one, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one] at h
  exact h

/-- **Under KL regularization toward a reference policy, if the error of a proxy reward is
independent of the true reward under the reference, then at every penalty $\beta > 0$ the divergence
of the optimal policy for the proxy from the reference is the sum of the divergences of the optimal
policies for the true reward and for the error; for the exponential tilts of the reference this
holds at every real $\beta$.** A policy is chosen for a proxy reward $r + e$, the sum of a true
reward $r$ and an error $e$, by maximizing its mean minus a penalty $\beta > 0$ times its divergence
from a reference policy, and the reference draws the true reward and the error independently; since
the exponential weight $\exp((r + e)/\beta)$ of a sum is the product $\exp(r/\beta) \exp(e/\beta)$,
the tilt by the error does not touch the true reward. Let $X$ be a type of prompts, $x \in X$, $Y$ a
finite set of responses, every subset of which is measurable, $\pi_{\mathrm{ref}}$ a reference
policy, which gives to each prompt a probability law on $Y$, and $r, e : X \times Y \to \mathbb{R}$.
For a reward $s$ and a real $\beta$ let
$\pi_s(y \mid x) = \pi_{\mathrm{ref}}(y \mid x) \exp(s(x, y)/\beta) / Z_s(x)$, where
$Z_s(x) = \sum_{y'} \pi_{\mathrm{ref}}(y' \mid x) \exp(s(x, y')/\beta)$; for $\beta > 0$ it is the
optimal policy of KL-regularized maximization of $s$ with penalty $\beta$. Assume that the true
reward $y \mapsto r(x, y)$ and the error $y \mapsto e(x, y)$ are independent when $y$ is drawn from
$\pi_{\mathrm{ref}}(\cdot \mid x)$. Write $D(\pi)$ for the Kullback–Leibler divergence
$\mathrm{KL}(\pi(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$, taken as a real number.
Then for every real $\beta$, $D(\pi_{r+e}) = D(\pi_r) + D(\pi_e)$.

Source: derived here, with its proof. -/
theorem klDiv_optimalPolicy_add_of_indepFun (r e : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hind : IndepFun (fun y => r (x, y)) (fun y => e (x, y)) (πref x).toMeasure) (β : ℝ) :
    (klDiv (optimalPolicy (r + e) πref β x).toMeasure (πref x).toMeasure).toReal =
      (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal +
        (klDiv (optimalPolicy e πref β x).toMeasure (πref x).toMeasure).toReal := by
  rw [(klDiv_optimalPolicy (r + e) πref x β).2, (klDiv_optimalPolicy r πref x β).2,
    (klDiv_optimalPolicy e πref x β).2, partitionFunction_add r e πref x hind β,
    Real.log_mul (partitionFunction_pos _ _ _ _).ne' (partitionFunction_pos _ _ _ _).ne']
  have h1 := (sum_optimalPolicy_add_of_indepFun r e πref x hind β).2 id
  have h2 := (sum_optimalPolicy_add_of_indepFun e r πref x hind.symm β).2 id
  rw [add_comm e r] at h2
  have hs : ∑ y, (optimalPolicy (r + e) πref β x y).toReal * (r + e) (x, y) =
      ∑ y, (optimalPolicy (r + e) πref β x y).toReal * r (x, y) +
        ∑ y, (optimalPolicy (r + e) πref β x y).toReal * e (x, y) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [id] at h1 h2
  rw [hs, h1, h2]
  ring

/-- **On three responses with reference probabilities $(1/5, 1/50, 39/50)$, true reward $(1, 0, 0)$
and error $(0, 3, 0)$, an error bounded by $3$ that depends on the true reward, the mean true reward
under the KL-regularized optimal policy for the proxy tends to $0$ as the penalty tends to $0$,
while under the optimal policy for the true reward it tends to $1$.** A policy is chosen for a proxy
reward $r + e$, the sum of a true reward $r$ and an error $e$, by maximizing its mean minus a
penalty $\beta > 0$ times its divergence from a reference policy. Take one prompt and three
responses with reference probabilities $1/5$, $1/50$ and $39/50$, true rewards $1$, $0$ and $0$, and
errors $0$, $3$ and $0$. For a reward $s$ and a real $\beta$ let $\pi_s$ be the policy proportional
to $\pi_{\mathrm{ref}}(y) \exp(s(y)/\beta)$, which for $\beta > 0$ is the optimal policy of
KL-regularized maximization of $s$ with penalty $\beta$, and let $u = \exp(1/\beta)$. Then

1. the true reward and the error are not independent under the reference;
2. for every real $\beta$, the mean true reward under $\pi_{r+e}$ is $10u/(10u + u^3 + 39)$;
3. for every real $\beta$, the mean true reward under $\pi_r$ is $u/(u + 4)$;
4. as $\beta$ tends to $0$ from above, the mean true reward under $\pi_{r+e}$ tends to $0$;
5. as $\beta$ tends to $0$ from above, the mean true reward under $\pi_r$ tends to $1$.

The error is $3$ on a response of true reward $0$.

Source: derived here. -/
theorem dependent_error_example (πref : Unit → PMF (Fin 3))
    (href : ∀ y, (πref () y).toReal = ![1 / 5, 1 / 50, 39 / 50] y) (r e : Unit × Fin 3 → ℝ)
    (hr : ∀ y, r ((), y) = ![1, 0, 0] y) (he : ∀ y, e ((), y) = ![0, 3, 0] y) :
    ¬ IndepFun (fun y => r ((), y)) (fun y => e ((), y)) (πref ()).toMeasure ∧
    (∀ β, ∑ y, (optimalPolicy (r + e) πref β () y).toReal * r ((), y) =
      10 * Real.exp (1 / β) / (10 * Real.exp (1 / β) + Real.exp (1 / β) ^ 3 + 39)) ∧
    (∀ β, ∑ y, (optimalPolicy r πref β () y).toReal * r ((), y) =
      Real.exp (1 / β) / (Real.exp (1 / β) + 4)) ∧
    Tendsto (fun β => ∑ y, (optimalPolicy (r + e) πref β () y).toReal * r ((), y))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β => ∑ y, (optimalPolicy r πref β () y).toReal * r ((), y)) (𝓝[>] 0) (𝓝 1) := by
  have hre : ∀ y, (r + e) ((), y) = ![1, 3, 0] y := by
    intro y
    fin_cases y <;> simp [hr, he]
  have hval1 : ∀ β, ∑ y, (optimalPolicy (r + e) πref β () y).toReal * r ((), y) =
      10 * Real.exp (1 / β) / (10 * Real.exp (1 / β) + Real.exp (1 / β) ^ 3 + 39) := by
    intro β
    have h3 : Real.exp (3 / β) = Real.exp (1 / β) ^ 3 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [optimalPolicy_toReal, partitionFunction, Fin.sum_univ_three, href, hr, hre]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_div, Real.exp_zero, h3]
    have hx := Real.exp_pos (1 / β)
    field_simp
    ring
  have hval2 : ∀ β, ∑ y, (optimalPolicy r πref β () y).toReal * r ((), y) =
      Real.exp (1 / β) / (Real.exp (1 / β) + 4) := by
    intro β
    simp only [optimalPolicy_toReal, partitionFunction, Fin.sum_univ_three, href, hr]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_div, Real.exp_zero]
    have hx := Real.exp_pos (1 / β)
    field_simp
    ring
  have hlim : Tendsto (fun β : ℝ => Real.exp (1 / β)) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun x => (one_div x).symm)
  refine ⟨fun hind => ?_, hval1, hval2, ?_, ?_⟩
  · have h := sum_mul_of_indepFun (πref ()) hind (fun t => if t = 0 then 1 else 0)
      (fun t => if t = 3 then 1 else 0)
    simp only [Fin.sum_univ_three, href, hr, he] at h
    norm_num at h
  · simp only [hval1]
    have hg : Tendsto (fun x : ℝ => 10 * x / (10 * x + x ^ 3 + 39)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => 10 / x) atTop (𝓝 0))
        ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ x by linarith) 3, sq_nonneg x]
    exact hg.comp hlim
  · simp only [hval2]
    have hg : Tendsto (fun x : ℝ => x / (x + 4)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ => 1 - 4 / (x + 4)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 4 tendsto_id))
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      field_simp
      ring
    exact hg.comp hlim

end Cslib.MachineLearning.KLRegularizedReward
