/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.DDGTree
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.KolmogorovDistance
public import MathlibExt.MeasureTheory.Measure.VariationDistanceOverlap
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact errors of distributional dynamic programming

Distributional dynamic programming computes the law of a return by applying the distributional
Bellman operator again and again. Take coin rewards: independent $R_t \in \{0, 1\}$, each equal
to $1$ with probability $p$, and a discount $\gamma$. The operator maps a law $\mu$ to the law of
$R + \gamma X$, where $R$ is a coin reward and $X$, independent of $R$, has law $\mu$. Started at
the point mass at $0$, it gives after $n$ steps the law of $G_n = \sum_{t < n} \gamma^t R_t$, and
for $0 \le \gamma < 1$ the law of the return $G = \sum_{t \ge 0} \gamma^t R_t$ is a fixed point.
How far is the law after $n$ steps from the law of the return? The answer depends on the distance
(`distBellman_iterate` gives the iterates and the fixed point).

* `wasserstein_eq`: for $0 \le \gamma < 1$, the error in the Wasserstein distance $W_1$ is exactly
  $\gamma^n p / (1 - \gamma)$.
* `returnLaw_singleton`: for $0 < \gamma < 1$ and $0 < p < 1$, the law of the return has no atom.
* `mutuallySingular`: for $0 < \gamma < 1$ and $0 < p < 1$, the two laws are mutually singular,
  at total variation distance $2$ (the largest value, twice the largest difference of
  probabilities), for every $n$.
* `kolmogorovDistance_eq`: for $0 < \gamma \le 1/2$ and $p > 0$, the Kolmogorov distance, the
  largest gap between the distribution functions, is exactly $\max(p, 1 - p)^n$.

**Reading.** For $0 < \gamma \le 1/2$ and $0 < p < 1$, the same run of $n$ steps is close in the
Wasserstein distance, with the error $\gamma^n p / (1 - \gamma)$, closes in the Kolmogorov distance
at the rate $\max(p, 1 - p)^n$, which does not depend on $\gamma$, and never closes in total
variation.

## References

* M. G. Bellemare, W. Dabney and R. Munos, *A distributional perspective on reinforcement learning*,
  Proceedings of the 34th International Conference on Machine Learning (2017).
* P. Lévy, *Sur les séries dont les termes sont des variables éventuelles indépendantes*, Studia
  Mathematica 3 (1931).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.DistributionalErrors

open Cslib.Algorithms.Lean.Sampling.DDGTree (coinStream)
open MeasureTheory ProbabilityTheory Filter Topology MathlibExt.DiscountedSum unitInterval
open scoped ENNReal NNReal

variable {p : I} {γ : ℝ} {n : ℕ}

/-- **Law of the discounted return.** For $p \in [0, 1]$ and a real number $\gamma$, the law of
$G = \sum_{t \ge 0} \gamma^t R_t$ for independent rewards $R_t \in \{0, 1\}$, each equal to $1$ with
probability $p$, where the sum is taken to be $0$ when it does not converge.

Source: introduced here as notation. -/
noncomputable def returnLaw (p : I) (γ : ℝ) : Measure ℝ :=
  (coinStream p).map fun ω => discountedValue γ fun t => ((ω t).toNat : ℝ)

/-- **Law of the return truncated after $n$ steps.** For $p \in [0, 1]$, a real number $\gamma$ and
a natural number $n$, the law of $G_n = \sum_{t < n} \gamma^t R_t$ for independent rewards
$R_t \in \{0, 1\}$, each equal to $1$ with probability $p$.

Source: introduced here as notation. -/
noncomputable def truncatedLaw (p : I) (γ : ℝ) (n : ℕ) : Measure ℝ :=
  (coinStream p).map fun ω => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n

/-- **Distributional Bellman operator for one state with coin rewards.** For $p \in [0, 1]$, a real
number $\gamma$ and a measure $\mu$ on the real line, the operator for one state whose reward is $1$
with probability $p$ and $0$ otherwise: it maps $\mu$ to the image of the product of the law of the
reward and $\mu$ under $(r, x) \mapsto r + \gamma x$. For a probability law $\mu$ this is the law of
$R + \gamma X$, where $R \in \{0, 1\}$ equals $1$ with probability $p$ and $X$, independent of $R$,
has law $\mu$.

Source: the distributional Bellman operator of M. G. Bellemare, W. Dabney and R. Munos, *A
distributional perspective on reinforcement learning*, Proceedings of the 34th International
Conference on Machine Learning (2017), in substance, written here for one state whose reward is $1$
with probability $p$ and $0$ otherwise. -/
noncomputable def distBellman (p : I) (γ : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ((bernoulliMeasure true false p).prod μ).map fun z => (z.1.toNat : ℝ) + γ * z.2

-- the rewards of a path
private lemma measurable_reward (t : ℕ) : Measurable fun ω : ℕ → Bool => ((ω t).toNat : ℝ) :=
  (measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp (measurable_pi_apply t)

private lemma reward_mem (b : Bool) : 0 ≤ (b.toNat : ℝ) ∧ (b.toNat : ℝ) ≤ 1 := by
  cases b <;> simp

-- the truncated return is measurable
private lemma measurable_truncated (n : ℕ) :
    Measurable fun ω : ℕ → Bool => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n := by
  unfold truncatedValue
  exact Finset.measurable_sum _ fun t _ => (measurable_reward t).const_mul _

-- the discounted series of a path converges
private lemma summable_path (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω : ℕ → Bool) :
    Summable fun t => γ ^ t * ((ω t).toNat : ℝ) :=
  summable_discounted (M := 1) hγ0 hγ1 fun t => by
    rw [abs_of_nonneg (reward_mem _).1]
    exact (reward_mem _).2

-- the return is measurable
private lemma measurable_return (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Measurable fun ω : ℕ → Bool => discountedValue γ fun t => ((ω t).toNat : ℝ) := by
  refine measurable_of_tendsto_metrizable (f := fun n ω =>
    truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) (fun n => measurable_truncated n) ?_
  exact tendsto_pi_nhds.2 fun ω => (summable_path hγ0 hγ1 ω).hasSum.tendsto_sum_nat

instance : IsProbabilityMeasure (truncatedLaw p γ n) := by
  unfold truncatedLaw
  infer_instance

instance : IsProbabilityMeasure (returnLaw p γ) := by
  unfold returnLaw
  infer_instance

-- put a first reward in front of a path
private def consPath (z : Bool × (ℕ → Bool)) : ℕ → Bool :=
  fun t => if t = 0 then z.1 else z.2 (t - 1)

private lemma measurable_consPath : Measurable consPath := by
  refine measurable_pi_iff.2 fun t => ?_
  unfold consPath
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    exact measurable_fst
  · simp only [ht, ↓reduceIte]
    exact (measurable_pi_apply (t - 1)).comp measurable_snd

-- the shift by one is injective
private lemma succ_injOn (s : Finset ℕ) : Set.InjOn (· + 1) ((· + 1) ⁻¹' (s : Set ℕ)) := by
  intro a _ b _ h
  simpa using h

-- a product over a finite set of natural numbers, split at `0`
private lemma prod_split_zero (s : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ s, f i = (if 0 ∈ s then f 0 else 1) *
      ∏ j ∈ s.preimage (· + 1) (succ_injOn s), f (j + 1) := by
  have h2 : ∏ j ∈ s.preimage (· + 1) (succ_injOn s), f (j + 1) =
      ∏ i ∈ s, if i = 0 then 1 else f i := by
    rw [← Finset.prod_preimage (fun j => j + 1) s (succ_injOn s)
      (fun i => if i = 0 then 1 else f i) (fun x _ hx => ?_)]
    · exact Finset.prod_congr rfl fun j _ => by simp
    · have hx0 : x = 0 := by
        by_contra h
        exact hx ⟨x - 1, by simp only; omega⟩
      simp [hx0]
  have h1 : (if 0 ∈ s then f 0 else 1) = ∏ i ∈ s, if i = 0 then f i else 1 := by
    rw [Finset.prod_ite_eq']
  rw [h1, h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

-- the law of the paths is the law of a first reward followed by an independent path
private lemma map_consPath :
    ((bernoulliMeasure true false p).prod (coinStream p)).map consPath = coinStream p := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : consPath ⁻¹' Set.pi (s : Set ℕ) t =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (s.preimage (· + 1) (succ_injOn s) : Set ℕ) (fun j => t (j + 1)) := by
    ext ⟨b, ω'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage,
      consPath]
    constructor
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · split_ifs with h0
        · simpa using h 0 h0
        · trivial
      · simpa using h (j + 1) hj
    · rintro ⟨h0, h1⟩ i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp only [↓reduceIte]
        simpa [hi] using h0
      · have := h1 (i - 1) (by rwa [Nat.sub_add_cancel hpos])
        simp only [show i ≠ 0 by omega, ↓reduceIte]
        rwa [Nat.sub_add_cancel hpos] at this
  rw [Measure.map_apply measurable_consPath (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    hpre, Measure.prod_prod, coinStream, Measure.infinitePi_pi _ (fun i _ => ht (i + 1)),
    prod_split_zero s]
  congr 1
  split_ifs <;> simp

-- the truncated return after a first reward
private lemma truncated_cons (b : Bool) (ω' : ℕ → Bool) (n : ℕ) :
    truncatedValue γ (fun t => ((consPath (b, ω') t).toNat : ℝ)) (n + 1) =
      (b.toNat : ℝ) + γ * truncatedValue γ (fun t => ((ω' t).toNat : ℝ)) n := by
  rw [truncatedValue, Finset.sum_range_succ']
  simp only [consPath, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, one_mul]
  rw [truncatedValue, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

-- the return after a first reward
private lemma discounted_cons (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (b : Bool) (ω' : ℕ → Bool) :
    discountedValue γ (fun t => ((consPath (b, ω') t).toNat : ℝ)) =
      (b.toNat : ℝ) + γ * discountedValue γ (fun t => ((ω' t).toNat : ℝ)) := by
  rw [discountedValue, (summable_path hγ0 hγ1 _).tsum_eq_zero_add]
  simp only [consPath, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, one_mul,
    ↓reduceIte]
  rw [discountedValue, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun t => by ring

-- one step of the operator on the law of a function of the path
private lemma distBellman_map {F : (ℕ → Bool) → ℝ} (hF : Measurable F) :
    distBellman p γ ((coinStream p).map F) =
      ((bernoulliMeasure true false p).prod (coinStream p)).map
        fun z => (z.1.toNat : ℝ) + γ * F z.2 := by
  rw [distBellman, ← Measure.map_id (μ := bernoulliMeasure true false p),
    Measure.map_prod_map _ _ measurable_id hF, Measure.map_map (by fun_prop)
      (measurable_id.prodMap hF), Measure.map_id]
  rfl

/-- **Distributional dynamic programming from the point mass at $0$ gives, after $n$ steps, the law
of the return truncated after $n$ steps, and for $0 \le \gamma < 1$ the law of the return is a fixed
point.** For $p \in [0, 1]$ and a real number $\gamma$, $n$ applications of the distributional
Bellman operator for coin rewards to the point mass at $0$ give the law of
$\sum_{t < n} \gamma^t R_t$ for every natural number $n$; for $0 \le \gamma < 1$ the operator maps
the law of the return to itself.

Source: that the law of the return is a fixed point of the distributional Bellman operator is, in
substance, the distributional Bellman equation of M. G. Bellemare, W. Dabney and R. Munos, *A
distributional perspective on reinforcement learning*, Proceedings of the 34th International
Conference on Machine Learning (2017). Derived here: the iterates from the point mass at $0$, and
the proofs for coin rewards. -/
theorem distBellman_iterate :
    (∀ n : ℕ, (distBellman p γ)^[n] (Measure.dirac 0) = truncatedLaw p γ n) ∧
      (0 ≤ γ → γ < 1 → distBellman p γ (returnLaw p γ) = returnLaw p γ) := by
  refine ⟨fun n => ?_, fun hγ0 hγ1 => ?_⟩
  · induction n with
    | zero =>
      simp only [Function.iterate_zero, id, truncatedLaw, truncatedValue, Finset.range_zero,
        Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, truncatedLaw, distBellman_map (measurable_truncated n),
        truncatedLaw]
      conv_rhs => rw [← map_consPath, Measure.map_map (measurable_truncated (n + 1))
        measurable_consPath]
      congr 1
      funext z
      exact (truncated_cons z.1 z.2 n).symm
  · rw [returnLaw, distBellman_map (measurable_return hγ0 hγ1)]
    conv_rhs => rw [← map_consPath, Measure.map_map (measurable_return hγ0 hγ1)
      measurable_consPath]
    congr 1
    funext z
    exact (discounted_cons hγ0 hγ1 z.1 z.2).symm

-- the mean reward
private lemma integral_reward (t : ℕ) :
    ∫ ω, ((ω t).toNat : ℝ) ∂(coinStream p) = p := by
  calc ∫ ω, ((ω t).toNat : ℝ) ∂(coinStream p)
      = ∫ b, (b.toNat : ℝ) ∂((coinStream p).map fun ω => ω t) :=
        (integral_map (μ := coinStream p) (φ := fun ω : ℕ → Bool => ω t)
          (f := fun b : Bool => (b.toNat : ℝ)) (measurable_pi_apply t).aemeasurable
          (measurable_of_countable fun b : Bool => (b.toNat : ℝ)).aestronglyMeasurable).symm
    _ = p := by
        rw [coinStream, Measure.infinitePi_map_eval, integral_bernoulliMeasure]
        simp

private lemma integrable_reward (t : ℕ) :
    Integrable (fun ω : ℕ → Bool => ((ω t).toNat : ℝ)) (coinStream p) :=
  Integrable.of_bound (measurable_reward t).aestronglyMeasurable 1 (Eventually.of_forall
    fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (reward_mem _).1]; exact (reward_mem _).2)

-- the mean truncated return
private lemma integral_truncated (n : ℕ) :
    ∫ ω, truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ∂(coinStream p) =
      ∑ t ∈ Finset.range n, γ ^ t * p := by
  unfold truncatedValue
  rw [integral_finsetSum _ fun t _ => (integrable_reward t).const_mul _]
  exact Finset.sum_congr rfl fun t _ => by rw [integral_const_mul, integral_reward]

private lemma integrable_truncated (n : ℕ) :
    Integrable (fun ω : ℕ → Bool => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n)
      (coinStream p) := by
  unfold truncatedValue
  exact integrable_finsetSum _ fun t _ => (integrable_reward t).const_mul _

-- the truncated returns are bounded and increase to the return
private lemma truncated_mem (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω : ℕ → Bool) (n : ℕ) :
    0 ≤ truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ∧
      truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤
        discountedValue γ (fun t => ((ω t).toNat : ℝ)) ∧
      discountedValue γ (fun t => ((ω t).toNat : ℝ)) ≤ (1 - γ)⁻¹ := by
  have hnn : ∀ t, 0 ≤ γ ^ t * ((ω t).toNat : ℝ) :=
    fun t => mul_nonneg (pow_nonneg hγ0 t) (reward_mem _).1
  refine ⟨Finset.sum_nonneg fun t _ => hnn t,
    (summable_path hγ0 hγ1 ω).sum_le_tsum _ fun t _ => hnn t, ?_⟩
  rw [discountedValue, ← tsum_geometric_of_lt_one hγ0 hγ1]
  exact (summable_path hγ0 hγ1 ω).tsum_le_tsum
    (fun t => mul_le_of_le_one_right (pow_nonneg hγ0 t) (reward_mem _).2)
    (summable_geometric_of_lt_one hγ0 hγ1)

private lemma integrable_return (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Integrable (fun ω : ℕ → Bool => discountedValue γ fun t => ((ω t).toNat : ℝ))
      (coinStream p) :=
  Integrable.of_bound (measurable_return hγ0 hγ1).aestronglyMeasurable (1 - γ)⁻¹
    (Eventually.of_forall fun ω => by
      obtain ⟨h0, h1, h2⟩ := truncated_mem hγ0 hγ1 ω 0
      rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans h1)]
      exact h2)

-- the mean return
private lemma integral_return (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∫ ω, discountedValue γ (fun t => ((ω t).toNat : ℝ)) ∂(coinStream p) = p / (1 - γ) := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := coinStream p)
    (F := fun n ω => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n)
    (f := fun ω => discountedValue γ fun t => ((ω t).toNat : ℝ)) (fun _ => (1 - γ)⁻¹)
    (fun n => (measurable_truncated n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => by
      obtain ⟨h0, h1, h2⟩ := truncated_mem hγ0 hγ1 ω n
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1.trans h2)
    (Eventually.of_forall fun ω => (summable_path hγ0 hγ1 ω).hasSum.tendsto_sum_nat)
  simp only [integral_truncated] at hlim
  have hgeom : Tendsto (fun n => ∑ t ∈ Finset.range n, γ ^ t * (p : ℝ)) atTop
      (𝓝 (p / (1 - γ))) := by
    have := ((hasSum_geometric_of_lt_one hγ0 hγ1).mul_right (p : ℝ)).tendsto_sum_nat
    rwa [← div_eq_inv_mul] at this
  exact tendsto_nhds_unique hlim hgeom

/-- **For $0 \le \gamma < 1$, the distributional dynamic programming error in the Wasserstein
distance $W_1$ is exactly $\gamma^n p / (1 - \gamma)$.** For $p \in [0, 1]$, $0 \le \gamma < 1$ and
every natural number $n$, the Wasserstein distance of order $1$ between the law of
$\sum_{t < n} \gamma^t R_t$ and the law of the return $\sum_{t \ge 0} \gamma^t R_t$, with
independent rewards $R_t \in \{0, 1\}$ equal to $1$ with probability $p$, is
$\gamma^n p / (1 - \gamma)$.

Source: derived here. That the distributional Bellman operator contracts in the Wasserstein
distance, by the factor $\gamma$, is in substance in M. G. Bellemare, W. Dabney and R. Munos, *A
distributional perspective on reinforcement learning*, Proceedings of the 34th International
Conference on Machine Learning (2017). -/
theorem wasserstein_eq (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein 1
        ⟨truncatedLaw p γ n, inferInstance⟩ ⟨returnLaw p γ, inferInstance⟩ =
      ENNReal.ofReal (γ ^ n * p / (1 - γ)) := by
  have hGm := measurable_return (γ := γ) hγ0 hγ1
  have hGnm := measurable_truncated (γ := γ) n
  have hsum : ∑ t ∈ Finset.range n, γ ^ t * (p : ℝ) = p / (1 - γ) - γ ^ n * p / (1 - γ) := by
    have h1 : 1 - γ ≠ 0 := by linarith
    have h2 : γ - 1 ≠ 0 := by linarith
    rw [← Finset.sum_mul, geom_sum_eq hγ1.ne, div_sub_div_same, div_mul_eq_mul_div,
      div_eq_div_iff h2 h1]
    ring
  have hgap : ∫ ω, (discountedValue γ (fun t => ((ω t).toNat : ℝ)) -
      truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) ∂(coinStream p) = γ ^ n * p / (1 - γ) := by
    rw [integral_sub (integrable_return hγ0 hγ1) (integrable_truncated n), integral_return hγ0 hγ1,
      integral_truncated, hsum]
    ring
  have hle : ∀ ω : ℕ → Bool, truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤
      discountedValue γ (fun t => ((ω t).toNat : ℝ)) := fun ω => (truncated_mem hγ0 hγ1 ω n).2.1
  apply le_antisymm
  · -- the coupling of the truncated return with the return
    let π : ProbabilityMeasure (ℝ × ℝ) :=
      ⟨(coinStream p).map fun ω => (truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n,
        discountedValue γ fun t => ((ω t).toNat : ℝ)), inferInstance⟩
    have hc : MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.IsCoupling
        ⟨truncatedLaw p γ n, inferInstance⟩ ⟨returnLaw p γ, inferInstance⟩ π := by
      constructor
      · change truncatedLaw p γ n = ((coinStream p).map _).map Prod.fst
        rw [Measure.map_map measurable_fst (hGnm.prodMk hGm)]
        rfl
      · change returnLaw p γ = ((coinStream p).map _).map Prod.snd
        rw [Measure.map_map measurable_snd (hGnm.prodMk hGm)]
        rfl
    refine (MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein_le_of_isCoupling
      (by norm_num) hc).trans (le_of_eq ?_)
    simp only [div_one, ENNReal.rpow_one]
    change ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂((coinStream p).map _) = _
    have hint : Integrable (fun ω : ℕ → Bool => discountedValue γ (fun t => ((ω t).toNat : ℝ)) -
        truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) (coinStream p) :=
      (integrable_return hγ0 hγ1).sub (integrable_truncated n)
    rw [lintegral_map measurable_edist (hGnm.prodMk hGm), ← hgap,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => sub_nonneg.2 (hle ω))]
    refine lintegral_congr fun ω => ?_
    rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle ω))]
  · -- the mean as a Lipschitz test function
    have h :=
      MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.lintegral_le_add_mul_wasserstein_one
      (g := Real.toNNReal) (K := 1) Real.lipschitzWith_toNNReal
      ⟨returnLaw p γ, inferInstance⟩ ⟨truncatedLaw p γ n, inferInstance⟩
    have hcomm := MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein_comm (X := ℝ) 1
      ⟨returnLaw p γ, inferInstance⟩ ⟨truncatedLaw p γ n, inferInstance⟩
    rw [hcomm] at h
    have hmeas : Measurable fun x : ℝ => (x.toNNReal : ℝ≥0∞) := by fun_prop
    have hA : ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(returnLaw p γ) = ENNReal.ofReal (p / (1 - γ)) := by
      rw [returnLaw, lintegral_map hmeas hGm]
      change ∫⁻ ω, ENNReal.ofReal (discountedValue γ fun t => ((ω t).toNat : ℝ))
        ∂(coinStream p) = _
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_return hγ0 hγ1)
        (Eventually.of_forall fun ω => (truncated_mem hγ0 hγ1 ω n).1.trans (hle ω)),
        integral_return hγ0 hγ1]
    have hB : ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(truncatedLaw p γ n) =
        ENNReal.ofReal (∑ t ∈ Finset.range n, γ ^ t * (p : ℝ)) := by
      rw [truncatedLaw, lintegral_map hmeas hGnm]
      change ∫⁻ ω, ENNReal.ofReal (truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n)
        ∂(coinStream p) = _
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_truncated n)
        (Eventually.of_forall fun ω => (truncated_mem hγ0 hγ1 ω n).1), integral_truncated]
    have h' : ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(returnLaw p γ) ≤
        ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(truncatedLaw p γ n) +
          MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein 1
            ⟨truncatedLaw p γ n, inferInstance⟩ ⟨returnLaw p γ, inferInstance⟩ := by
      have := h
      simp only [ENNReal.coe_one, one_mul] at this
      exact this
    rw [hA, hB, hsum] at h'
    have hnn : 0 ≤ (p : ℝ) / (1 - γ) - γ ^ n * p / (1 - γ) := by
      rw [← hsum]
      exact Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hγ0 t) p.2.1
    calc ENNReal.ofReal (γ ^ n * p / (1 - γ))
        = ENNReal.ofReal (p / (1 - γ)) - ENNReal.ofReal (p / (1 - γ) - γ ^ n * p / (1 - γ)) := by
          rw [← ENNReal.ofReal_sub _ hnn]
          ring_nf
      _ ≤ _ := tsub_le_iff_left.2 h'

-- the atoms of the return law are averages of two of its atoms
private lemma atom_eq (hγ0 : 0 < γ) (hγ1 : γ < 1) (y : ℝ) :
    (returnLaw p γ).real {y} = p * (returnLaw p γ).real {(y - 1) / γ} +
      (1 - p) * (returnLaw p γ).real {y / γ} := by
  have hfix := (distBellman_iterate (p := p) (γ := γ)).2 hγ0.le hγ1
  have hmeas : Measurable fun z : Bool × ℝ => (z.1.toNat : ℝ) + γ * z.2 := by fun_prop
  have hpre : (fun z : Bool × ℝ => (z.1.toNat : ℝ) + γ * z.2) ⁻¹' {y} =
      ({true} ×ˢ {(y - 1) / γ}) ∪ ({false} ×ˢ {y / γ}) := by
    ext ⟨b, x⟩
    cases b <;> simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod,
      Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] <;>
    constructor <;> intro h <;> simp_all <;> field_simp <;> linarith
  conv_lhs => rw [← hfix]
  rw [distBellman, measureReal_def, Measure.map_apply hmeas (measurableSet_singleton y), hpre,
    measure_union (by simp) ((measurableSet_singleton _).prod
      (measurableSet_singleton _)), Measure.prod_prod, Measure.prod_prod,
    bernoulliMeasure_apply_of_mem_of_notMem _ (by simp) (by simp) (by simp),
    bernoulliMeasure_apply_of_notMem_of_mem _ (by simp) (by simp) (by simp)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    measureReal_def, measureReal_def]
  simp

-- a probability law on the real line whose atoms satisfy the two-map averaging relation of the
-- return has no atom
private lemma no_atom_of_average (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h : ∀ y, μ.real {y} = a * μ.real {(y - 1) / γ} + b * μ.real {y / γ}) (y : ℝ) :
    μ.real {y} = 0 := by
  by_contra hy
  have hc : 0 < μ.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
  set c := μ.real {y} with hcdef
  -- the atoms of mass at least c form a finite set
  have hfin : {z : ℝ | c ≤ μ.real {z}}.Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hsum : ∑ z ∈ T, μ.real {z} ≤ 1 := by
      rw [sum_measureReal_singleton]
      exact measureReal_le_one
    have hge : (N : ℝ) * c ≤ ∑ z ∈ T, μ.real {z} := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hz => hT hz
    have : (1 / c) * c < (N : ℝ) * c := mul_lt_mul_of_pos_right hN hc
    rw [one_div, inv_mul_cancel₀ hc.ne'] at this
    linarith
  -- a heaviest atom
  obtain ⟨w, hw, hwmax⟩ := hfin.toFinset.exists_max_image (fun z => μ.real {z})
    ⟨y, by simp [hcdef]⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw hwmax
  set M := μ.real {w} with hMdef
  have hle : ∀ z, μ.real {z} ≤ M := fun z => by
    by_cases hz : c ≤ μ.real {z}
    · exact hwmax z hz
    · linarith
  -- the heaviest atoms are mapped to heaviest atoms by both maps
  have hstep : ∀ z, μ.real {z} = M → μ.real {(z - 1) / γ} = M ∧ μ.real {z / γ} = M := by
    intro z hz
    have h1 := hle ((z - 1) / γ)
    have h2 := hle (z / γ)
    have := h z
    constructor <;> nlinarith
  have hAfin : {z : ℝ | μ.real {z} = M}.Finite :=
    hfin.subset fun z hz => by simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hz]; exact hw
  obtain ⟨u, hu, humax⟩ := hAfin.toFinset.exists_max_image (fun z => |z|)
    ⟨w, by simpa using hMdef.symm⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu humax
  have hu0 : u = 0 := by
    have := humax (u / γ) (hstep u hu).2
    rw [abs_div, abs_of_pos hγ0, div_le_iff₀ hγ0] at this
    have : |u| * (1 - γ) ≤ 0 := by nlinarith
    have := abs_nonneg u
    have : |u| = 0 := by nlinarith
    exact abs_eq_zero.1 this
  have := humax ((u - 1) / γ) (hstep u hu).1
  rw [hu0, abs_zero, zero_sub, abs_div, abs_neg, abs_one, abs_of_pos hγ0] at this
  have : 0 < 1 / γ := by positivity
  linarith

/-- **For $0 < \gamma < 1$ and $0 < p < 1$, the law of the return has no atom.** For $0 < p < 1$ and
$0 < \gamma < 1$, the return $\sum_{t \ge 0} \gamma^t R_t$, with independent rewards
$R_t \in \{0, 1\}$ equal to $1$ with probability $p$, takes each real value $y$ with probability
$0$.

Source: in substance, the criterion of P. Lévy for atoms of the sum of a convergent series of
independent random variables with discrete laws, here with no atom since every term $\gamma^t R_t$
takes its likelier value with probability $\max(p, 1 - p) < 1$: P. Lévy, *Sur les séries dont les
termes sont des variables éventuelles indépendantes*, Studia Mathematica 3 (1931). Derived here: the
proof from the fixed point. -/
theorem returnLaw_singleton (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (y : ℝ) : returnLaw p γ {y} = 0 := by
  have := no_atom_of_average (returnLaw p γ) hp0 (by linarith : (0 : ℝ) < 1 - p) (by ring)
    hγ0 hγ1 (atom_eq hγ0 hγ1) y
  rwa [measureReal_eq_zero_iff] at this

/-- **For $0 < \gamma < 1$ and $0 < p < 1$, the law of the return truncated after $n$ steps and the
law of the return are mutually singular, at total variation distance $2$.** For $0 < p < 1$,
$0 < \gamma < 1$ and every natural number $n$, the law of $\sum_{t < n} \gamma^t R_t$ and the law of
$\sum_{t \ge 0} \gamma^t R_t$, with independent rewards $R_t \in \{0, 1\}$ equal to $1$ with
probability $p$, are carried by disjoint sets, and their total variation distance, the total
variation norm of their difference, is $2$: its largest value, twice the largest difference of
probabilities.

Source: derived here. That the distributional Bellman operator is not a contraction in the total
variation distance is discussed, in substance, in M. G. Bellemare, W. Dabney and R. Munos, *A
distributional perspective on reinforcement learning*, Proceedings of the 34th International
Conference on Machine Learning (2017). -/
theorem mutuallySingular (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (n : ℕ) :
    truncatedLaw p γ n ⟂ₘ returnLaw p γ ∧ tvDist (truncatedLaw p γ n) (returnLaw p γ) = 2 := by
  have hatom : ∀ y, (returnLaw p γ) {y} = 0 := returnLaw_singleton hp0 hp1 hγ0 hγ1
  have : NullSingletonClass (returnLaw p γ) := ⟨hatom⟩
  -- the truncated return takes finitely many values
  set v : (Fin n → Bool) → ℝ := fun a => truncatedValue γ
    (fun t => ((if h : t < n then a ⟨t, h⟩ else false).toNat : ℝ)) n with hv
  have hrange : ∀ ω : ℕ → Bool, truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ∈ Set.range v := by
    intro ω
    refine ⟨fun i => ω i, ?_⟩
    simp only [hv, truncatedValue]
    exact Finset.sum_congr rfl fun t ht => by
      simp only [Finset.mem_range.1 ht, ↓reduceDIte]
  have hms : truncatedLaw p γ n ⟂ₘ returnLaw p γ := by
    refine ⟨(Set.range v)ᶜ, (Set.finite_range v).measurableSet.compl, ?_, ?_⟩
    · rw [truncatedLaw, Measure.map_apply (measurable_truncated n)
        (Set.finite_range v).measurableSet.compl]
      have : (fun ω : ℕ → Bool => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) ⁻¹'
          (Set.range v)ᶜ = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact hrange ω
      rw [this, measure_empty]
    · rw [compl_compl]
      exact (Set.finite_range v).countable.measure_zero _
  refine ⟨hms, ?_⟩
  rw [(mutuallySingular_iff_tvDist_eq_mass_add _ _).1 hms, probReal_univ, probReal_univ]
  norm_num

-- the value of a pattern of the first `n` rewards
private noncomputable def patValue (γ : ℝ) {n : ℕ} (a : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, γ ^ (i : ℕ) * ((a i).toNat : ℝ)

private lemma truncated_eq_patValue (ω : ℕ → Bool) (n : ℕ) :
    truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n = patValue γ (fun i : Fin n => ω i) := by
  rw [truncatedValue, patValue]
  exact (Fin.sum_univ_eq_sum_range (fun t => γ ^ t * ((ω t).toNat : ℝ)) n).symm

private lemma patValue_succ {n : ℕ} (a : Fin (n + 1) → Bool) :
    patValue γ a = ((a 0).toNat : ℝ) + γ * patValue γ (Fin.tail a) := by
  rw [patValue, Fin.sum_univ_succ, patValue, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.tail]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

-- a pattern value lies between `0` and `(1 - γ ^ n) / (1 - γ)`
private lemma patValue_mem (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n : ℕ} (a : Fin n → Bool) :
    0 ≤ patValue γ a ∧ (1 - γ) * patValue γ a ≤ 1 - γ ^ n := by
  induction n with
  | zero => simp [patValue]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih (Fin.tail a)
    obtain ⟨r0, r1⟩ := reward_mem (a 0)
    rw [patValue_succ]
    constructor
    · positivity
    · rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left r1 (by linarith : (0 : ℝ) ≤ 1 - γ),
        mul_le_mul_of_nonneg_left h1 hγ0]

-- for `γ ≤ 1 / 2`, distinct patterns have values at least `γ ^ n / (1 - γ)` apart
private lemma patValue_sep (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) {n : ℕ} (a b : Fin n → Bool)
    (hab : a ≠ b) : γ ^ n ≤ (1 - γ) * |patValue γ a - patValue γ b| := by
  induction n with
  | zero => exact absurd (Subsingleton.elim a b) hab
  | succ n ih =>
    rw [patValue_succ, patValue_succ (a := b)]
    by_cases h0 : a 0 = b 0
    · have htl : Fin.tail a ≠ Fin.tail b := by
        intro h
        apply hab
        rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h0, h]
      have := ih (Fin.tail a) (Fin.tail b) htl
      rw [h0, show ((b 0).toNat : ℝ) + γ * patValue γ (Fin.tail a) -
        (((b 0).toNat : ℝ) + γ * patValue γ (Fin.tail b)) =
          γ * (patValue γ (Fin.tail a) - patValue γ (Fin.tail b)) by ring, abs_mul,
        abs_of_pos hγ0, pow_succ]
      nlinarith
    · obtain ⟨a0, a1⟩ := patValue_mem hγ0.le (by linarith) (Fin.tail a)
      obtain ⟨b0, b1⟩ := patValue_mem hγ0.le (by linarith) (Fin.tail b)
      have hpow : 0 ≤ γ ^ n := pow_nonneg hγ0.le n
      have hγn : γ ^ n ≤ 1 := pow_le_one₀ hγ0.le (by linarith)
      have hd : ((a 0).toNat : ℝ) - (b 0).toNat = 1 ∨ ((a 0).toNat : ℝ) - (b 0).toNat = -1 := by
        cases ha : a 0 <;> cases hb : b 0 <;> simp_all
      rw [pow_succ]
      rcases hd with hd | hd
      · rw [show ((a 0).toNat : ℝ) + γ * patValue γ (Fin.tail a) -
          (((b 0).toNat : ℝ) + γ * patValue γ (Fin.tail b)) =
            1 + γ * (patValue γ (Fin.tail a) - patValue γ (Fin.tail b)) by linarith]
        have : 0 ≤ 1 + γ * (patValue γ (Fin.tail a) - patValue γ (Fin.tail b)) := by nlinarith
        rw [abs_of_nonneg this]
        nlinarith
      · rw [show ((a 0).toNat : ℝ) + γ * patValue γ (Fin.tail a) -
          (((b 0).toNat : ℝ) + γ * patValue γ (Fin.tail b)) =
            -(1 + γ * (patValue γ (Fin.tail b) - patValue γ (Fin.tail a))) by linarith, abs_neg]
        have : 0 ≤ 1 + γ * (patValue γ (Fin.tail b) - patValue γ (Fin.tail a)) := by nlinarith
        rw [abs_of_nonneg this]
        nlinarith

-- the return minus the truncated return is the discounted tail
private lemma return_sub_truncated (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω : ℕ → Bool) (n : ℕ) :
    discountedValue γ (fun t => ((ω t).toNat : ℝ)) -
        truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n =
      ∑' t, γ ^ (t + n) * ((ω (t + n)).toNat : ℝ) := by
  rw [discountedValue, truncatedValue, ← (summable_path hγ0 hγ1 ω).sum_add_tsum_nat_add n]
  ring

private lemma summable_tail (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω : ℕ → Bool) (n : ℕ) :
    Summable fun t => γ ^ (t + n) * ((ω (t + n)).toNat : ℝ) :=
  (summable_nat_add_iff n).2 (summable_path hγ0 hγ1 ω)

-- the discounted tail after `n` steps is at most `γ ^ n / (1 - γ)`
private lemma tail_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω : ℕ → Bool) (n : ℕ) :
    (1 - γ) * (discountedValue γ (fun t => ((ω t).toNat : ℝ)) -
      truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) ≤ γ ^ n := by
  rw [return_sub_truncated hγ0 hγ1]
  have h : ∑' t, γ ^ (t + n) * ((ω (t + n)).toNat : ℝ) ≤ γ ^ n * (1 - γ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hγ0 hγ1, ← tsum_mul_left]
    refine (summable_tail hγ0 hγ1 ω n).tsum_le_tsum (fun t => ?_)
      ((summable_geometric_of_lt_one hγ0 hγ1).mul_left _)
    rw [pow_add, mul_comm (γ ^ t)]
    exact mul_le_of_le_one_right (by positivity) (reward_mem _).2
  have h1 : 0 < 1 - γ := by linarith
  calc (1 - γ) * ∑' t, γ ^ (t + n) * ((ω (t + n)).toNat : ℝ) ≤ (1 - γ) * (γ ^ n * (1 - γ)⁻¹) :=
        mul_le_mul_of_nonneg_left h h1.le
    _ = γ ^ n := by field_simp

-- when the return equals the truncated return, every later reward is `0`
private lemma reward_eq_false (hγ0 : 0 < γ) (hγ1 : γ < 1) {ω : ℕ → Bool} {n : ℕ}
    (h : discountedValue γ (fun t => ((ω t).toNat : ℝ)) =
      truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) {t : ℕ} (ht : n ≤ t) : ω t = false := by
  have hz := return_sub_truncated hγ0.le hγ1 ω n
  rw [h, sub_self] at hz
  by_contra hne
  have htrue : ω t = true := by simpa using hne
  have hle := (summable_tail hγ0.le hγ1 ω n).le_tsum (t - n)
    (fun j _ => mul_nonneg (pow_nonneg hγ0.le _) (reward_mem _).1)
  rw [Nat.sub_add_cancel ht, htrue, ← hz] at hle
  have : 0 < γ ^ t := pow_pos hγ0 t
  simp at hle
  linarith

-- the paths that start with a pattern followed by `m` zero rewards
private def cyl {n : ℕ} (a : Fin n → Bool) (m : ℕ) : Set (ℕ → Bool) :=
  Set.pi (Finset.range (n + m) : Set ℕ) fun t => {if h : t < n then a ⟨t, h⟩ else false}

private lemma mem_cyl {n : ℕ} (a : Fin n → Bool) (m : ℕ) (ω : ℕ → Bool) :
    ω ∈ cyl a m ↔ (∀ i : Fin n, ω i = a i) ∧ ∀ t, n ≤ t → t < n + m → ω t = false := by
  simp only [cyl, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun t ht1 ht2 => ?_⟩
    · have := h i (by omega)
      simpa [i.2] using this
    · have := h t ht2
      simpa [show ¬ t < n by omega] using this
  · rintro ⟨h1, h2⟩ t ht
    by_cases htn : t < n
    · simpa [htn] using h1 ⟨t, htn⟩
    · simpa [htn] using h2 t (by omega) ht

private lemma ber_real (b : Bool) :
    (bernoulliMeasure true false p).real {b} = if b then (p : ℝ) else 1 - p := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (by simp) (by simp) (by simp)]
    simp
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (by simp) (by simp) (by simp)]
    simp

private lemma measureReal_cyl {n : ℕ} (a : Fin n → Bool) (m : ℕ) :
    (coinStream p).real (cyl a m) = (∏ i : Fin n, if a i then (p : ℝ) else 1 - p) * (1 - p) ^ m
    := by
  rw [measureReal_def, cyl, coinStream,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), ENNReal.toReal_prod,
    Finset.prod_range_add]
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← measureReal_def]
    simp only [i.2, ↓reduceDIte]
    rw [ber_real]
  · rw [show (1 - (p : ℝ)) ^ m = ∏ _k ∈ Finset.range m, (1 - (p : ℝ)) by
      rw [Finset.prod_const, Finset.card_range]]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← measureReal_def]
    simp only [show ¬ n + k < n by omega, ↓reduceDIte]
    rw [ber_real]
    simp

-- a pattern has probability at most `max p (1 - p) ^ n`, with equality for a constant pattern
-- of the likelier reward
private lemma prod_pattern_le {n : ℕ} (a : Fin n → Bool) :
    (∏ i : Fin n, if a i then (p : ℝ) else 1 - p) ≤ max (p : ℝ) (1 - p) ^ n := by
  calc (∏ i : Fin n, if a i then (p : ℝ) else 1 - p) ≤ ∏ _i : Fin n, max (p : ℝ) (1 - p) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · split_ifs
          · exact p.2.1
          · linarith [p.2.2]
        · split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma prod_likelier (n : ℕ) :
    (∏ _i : Fin n, if (decide ((1 : ℝ) - p ≤ p)) then (p : ℝ) else 1 - p) = max (p : ℝ) (1 - p) ^ n
    := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases h : (1 : ℝ) - p ≤ p
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [max_eq_right (by linarith)]

-- the Kolmogorov gap at `x` is the probability that the truncated return is at most `x` and the
-- return above `x`
private lemma edist_cdf (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) (x : ℝ) :
    edist (cdf (truncatedLaw p γ n) x) (cdf (returnLaw p γ) x) =
      ENNReal.ofReal ((coinStream p).real {ω | truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤
        x ∧ x < discountedValue γ (fun t => ((ω t).toNat : ℝ))}) := by
  have hGm := measurable_return (γ := γ) hγ0 hγ1
  have hGnm := measurable_truncated (γ := γ) n
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, truncatedLaw, returnLaw,
    map_measureReal_apply hGnm measurableSet_Iic, map_measureReal_apply hGm measurableSet_Iic]
  have hsub := measureReal_inter_add_sdiff (μ := coinStream p)
    (s := (fun ω : ℕ → Bool => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) ⁻¹' Set.Iic x)
    (hGm (measurableSet_Iic (a := x)))
  have hinter : (fun ω : ℕ → Bool => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) ⁻¹'
      Set.Iic x ∩ (fun ω : ℕ → Bool => discountedValue γ fun t => ((ω t).toNat : ℝ)) ⁻¹'
        Set.Iic x = (fun ω : ℕ → Bool => discountedValue γ fun t => ((ω t).toNat : ℝ)) ⁻¹'
        Set.Iic x := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_right_iff_imp]
    exact fun h => (truncated_mem hγ0 hγ1 ω n).2.1.trans h
  have hdiff : (fun ω : ℕ → Bool => truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n) ⁻¹'
      Set.Iic x \ (fun ω : ℕ → Bool => discountedValue γ fun t => ((ω t).toNat : ℝ)) ⁻¹'
        Set.Iic x = {ω | truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤ x ∧
          x < discountedValue γ (fun t => ((ω t).toNat : ℝ))} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic, not_le, Set.mem_ofPred_eq]
  rw [hinter, hdiff] at hsub
  rw [edist_dist, Real.dist_eq, ← hsub, add_sub_cancel_left, abs_of_nonneg measureReal_nonneg]

/-- **For $0 < \gamma \le 1/2$ and $0 < p$, the distributional dynamic programming error in the
Kolmogorov distance is exactly $\max(p, 1 - p)^n$.** For $0 < p \le 1$, $0 < \gamma \le 1/2$ and
every natural number $n$, the largest distance between the distribution functions of
$\sum_{t < n} \gamma^t R_t$ and of $\sum_{t \ge 0} \gamma^t R_t$, with independent rewards
$R_t \in \{0, 1\}$ equal to $1$ with probability $p$, is $\max(p, 1 - p)^n$.

Source: derived here. The Kolmogorov distance between return laws is also discussed, in substance,
in M. G. Bellemare, W. Dabney and R. Munos, *A distributional perspective on reinforcement
learning*, Proceedings of the 34th International Conference on Machine Learning (2017). -/
theorem kolmogorovDistance_eq (hp0 : 0 < (p : ℝ)) (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) (n : ℕ) :
    kolmogorovDistance ⟨truncatedLaw p γ n, inferInstance⟩ ⟨returnLaw p γ, inferInstance⟩ =
      ENNReal.ofReal (max (p : ℝ) (1 - p) ^ n) := by
  have hγ1 : γ < 1 := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  -- at every point the gap is at most the probability of one pattern
  have hupper : ∀ x, (coinStream p).real {ω | truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤
      x ∧ x < discountedValue γ (fun t => ((ω t).toNat : ℝ))} ≤ max (p : ℝ) (1 - p) ^ n := by
    intro x
    by_cases hE : ∃ ω₀ : ℕ → Bool, truncatedValue γ (fun t => ((ω₀ t).toNat : ℝ)) n ≤ x ∧
        x < discountedValue γ (fun t => ((ω₀ t).toNat : ℝ))
    · obtain ⟨ω₀, h₀1, h₀2⟩ := hE
      have hsub : {ω | truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤ x ∧
          x < discountedValue γ (fun t => ((ω t).toNat : ℝ))} ⊆ cyl (fun i : Fin n => ω₀ i) 0 := by
        rintro ω ⟨h1, h2⟩
        rw [mem_cyl]
        refine ⟨fun i => ?_, fun t ht1 ht2 => by omega⟩
        by_contra hne
        have hab : (fun i : Fin n => ω i) ≠ fun i : Fin n => ω₀ i := fun h => hne (congrFun h i)
        have hsep := patValue_sep hγ0 hγ _ _ hab
        have t0 := tail_le hγ0.le hγ1 ω₀ n
        have t1 := tail_le hγ0.le hγ1 ω n
        rw [truncated_eq_patValue] at h₀1 h1 t0 t1
        rcases le_total (patValue γ fun i : Fin n => ω i) (patValue γ fun i : Fin n => ω₀ i)
          with hle | hle
        · rw [abs_of_nonpos (by linarith)] at hsep
          nlinarith
        · rw [abs_of_nonneg (by linarith)] at hsep
          nlinarith
      calc _ ≤ (coinStream p).real (cyl (fun i : Fin n => ω₀ i) 0) := measureReal_mono hsub
        _ ≤ _ := by
          rw [measureReal_cyl, pow_zero, mul_one]
          exact prod_pattern_le _
    · push Not at hE
      have : {ω : ℕ → Bool | truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤ x ∧
          x < discountedValue γ (fun t => ((ω t).toNat : ℝ))} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        exact hE ω
      rw [this, measureReal_empty]
      exact pow_nonneg (le_max_of_le_left p.2.1) n
  -- at the value of the likelier constant pattern the gap is the probability of that pattern
  set a : Fin n → Bool := fun _ => decide ((1 : ℝ) - p ≤ p) with ha
  have hlower : max (p : ℝ) (1 - p) ^ n ≤ (coinStream p).real {ω |
      truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤ patValue γ a ∧
        patValue γ a < discountedValue γ (fun t => ((ω t).toNat : ℝ))} := by
    -- the paths of the pattern whose return equals the truncated return have probability 0
    have hzero : (coinStream p).real (cyl a 0 ∩ {ω | discountedValue γ
        (fun t => ((ω t).toNat : ℝ)) = truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n}) = 0 := by
      have hbound : ∀ m : ℕ, (coinStream p).real (cyl a 0 ∩ {ω | discountedValue γ
          (fun t => ((ω t).toNat : ℝ)) = truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n}) ≤
          max (p : ℝ) (1 - p) ^ n * (1 - p) ^ m := by
        intro m
        calc _ ≤ (coinStream p).real (cyl a m) := by
              refine measureReal_mono fun ω hω => ?_
              obtain ⟨h1, h2⟩ := hω
              rw [mem_cyl] at h1 ⊢
              exact ⟨h1.1, fun t ht _ => reward_eq_false hγ0 hγ1 h2 ht⟩
          _ = _ := by rw [measureReal_cyl, prod_likelier]
      have hlim : Tendsto (fun m : ℕ => max (p : ℝ) (1 - p) ^ n * (1 - p) ^ m) atTop
          (𝓝 (max (p : ℝ) (1 - p) ^ n * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [p.2.2]) (by linarith)).const_mul _
      rw [mul_zero] at hlim
      exact le_antisymm (ge_of_tendsto' hlim hbound) measureReal_nonneg
    have hcover : cyl a 0 ⊆ {ω | truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n ≤ patValue γ a ∧
        patValue γ a < discountedValue γ (fun t => ((ω t).toNat : ℝ))} ∪
        (cyl a 0 ∩ {ω | discountedValue γ (fun t => ((ω t).toNat : ℝ)) =
          truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n}) := by
      intro ω hω
      have hpat : truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n = patValue γ a := by
        rw [truncated_eq_patValue]
        congr 1
        funext i
        exact ((mem_cyl a 0 ω).1 hω).1 i
      by_cases heq : discountedValue γ (fun t => ((ω t).toNat : ℝ)) =
          truncatedValue γ (fun t => ((ω t).toNat : ℝ)) n
      · exact Or.inr ⟨hω, heq⟩
      · refine Or.inl ⟨hpat.le, ?_⟩
        rw [← hpat]
        exact lt_of_le_of_ne (truncated_mem hγ0.le hγ1 ω n).2.1 (Ne.symm heq)
    calc max (p : ℝ) (1 - p) ^ n = (coinStream p).real (cyl a 0) := by
          rw [measureReal_cyl, prod_likelier, pow_zero, mul_one]
      _ ≤ _ := (measureReal_mono hcover).trans (measureReal_union_le _ _)
      _ = _ := by rw [hzero, add_zero]
  unfold ProbabilityTheory.kolmogorovDistance
  refine le_antisymm (iSup_le fun x => ?_) (le_iSup_of_le (patValue γ a) ?_)
  · change edist (cdf (truncatedLaw p γ n) x) (cdf (returnLaw p γ) x) ≤ _
    rw [edist_cdf hγ0.le hγ1]
    exact ENNReal.ofReal_le_ofReal (hupper x)
  · change _ ≤ edist (cdf (truncatedLaw p γ n) _) (cdf (returnLaw p γ) _)
    rw [edist_cdf hγ0.le hγ1]
    exact ENNReal.ofReal_le_ofReal hlower

end Cslib.Algorithms.Lean.MarkovDecision.DistributionalErrors
