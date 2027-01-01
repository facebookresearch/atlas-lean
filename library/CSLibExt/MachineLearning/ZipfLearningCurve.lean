/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Features drawn from a Zipf law give a power-law learning curve

Features $k = 0, 1, 2, \dots$ occur with probabilities $p_k$, and a learner sees $n$ independent
training draws and then a test draw independent of them. The learner is defined to be right
exactly on the features it has seen, so its error is the probability that the test feature is
absent from the training draws,

$$U_n = \sum_k p_k (1 - p_k)^n.$$

For every law, the frequent features cost at most $1/(e n)$ each and the rare ones at most their
total mass, while the features of probability at most $t$ cost at least $(1 - t)^n$ times their
total mass. For the Zipf law $p_k \propto (k + 1)^{-(1 + \alpha)}$ with $\alpha > 0$, these
bounds give $U_n$ of order $n^{-\alpha/(1 + \alpha)}$ for every $n \ge 1$, with explicit constants:
the learning curve is a power law whose exponent is set by the tail of the feature frequencies.

* `unseenMass`: the error $U_n$.
* `unseen_probability`: for $n + 1$ independent draws $X_0, \dots, X_n$ with law $p$ on the
  natural numbers, the probability that $X_n$ differs from $X_0, \dots, X_{n-1}$ is $U_n$.
* `unseenMass_bounds`: for every law $p$ and $n \ge 1$,
  $U_n \le |S|/(e n) + \sum_{k \notin S} p_k$ for every finite set $S$, and
  $U_n \ge (1 - t)^n \sum_{p_k \le t} p_k$ for $0 \le t \le 1$.
* `zipfLaw`: the Zipf law $p_k = (k + 1)^{-(1 + \alpha)} / \sum_j (j + 1)^{-(1 + \alpha)}$.
* `zipf_learning_curve`: for $\alpha > 0$ and every $n \ge 1$, the Zipf law is a law with
  positive weights, $U_n \ge 4^{-\alpha} n^{-\alpha/(1 + \alpha)} / (3 (1 + \alpha))$, and
  $U_n \le (1 + 1/\alpha) n^{-\alpha/(1 + \alpha)}$.

## References

* M. Hutter, *Learning curve theory*, preprint, 2021.
-/

@[expose] public section

namespace Cslib.MachineLearning.ZipfLearningCurve

open MeasureTheory ProbabilityTheory Finset Filter Topology

-- The mean value theorem for $t \mapsto t^{-\alpha}$ on $[x, x + 1]$.
private theorem rpow_step {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (x + 1) ^ (-(1 + α)) ≤ (x ^ (-α) - (x + 1) ^ (-α)) / α ∧
      (x ^ (-α) - (x + 1) ^ (-α)) / α ≤ x ^ (-(1 + α)) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-α)) (Set.Icc x (x + 1)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hder : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun t : ℝ => t ^ (-α)) (-α * t ^ (-α - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-α))
    (fun t => -α * t ^ (-α - 1)) (by linarith) hcont hder
  have hc0 : 0 < c := by linarith [hc.1]
  have heq : (x ^ (-α) - (x + 1) ^ (-α)) / α = c ^ (-(1 + α)) := by
    have h1 : x + 1 - x = 1 := by ring
    rw [h1, div_one] at hceq
    have : -α - 1 = -(1 + α) := by ring
    rw [this] at hceq
    field_simp
    linarith
  rw [heq]
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)

-- The tail of the Zipf weights from index $m \ge 1$ is at most $m^{-\alpha}/\alpha$.
private theorem tail_upper {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α)) ≤ (m : ℝ) ^ (-α) / α := by
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun N => ?_
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc ∑ k ∈ range N, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α))
      ≤ ∑ k ∈ range N, ((((k + m : ℕ) : ℝ)) ^ (-α) - (((k + 1 + m : ℕ) : ℝ)) ^ (-α)) / α := by
        refine sum_le_sum fun k _ => ?_
        have hx : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by push_cast; positivity
        have h := (rpow_step hα hx).1
        have e : (((k + 1 + m : ℕ) : ℝ)) = ((k + m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [e]; exact h
    _ = ((((0 + m : ℕ) : ℝ)) ^ (-α) - (((N + m : ℕ) : ℝ)) ^ (-α)) / α := by
        rw [← Finset.sum_div, Finset.sum_range_sub' (fun k => (((k + m : ℕ) : ℝ)) ^ (-α)) N]
    _ ≤ (m : ℝ) ^ (-α) / α := by
        have : (0 : ℝ) ≤ (((N + m : ℕ) : ℝ)) ^ (-α) := by positivity
        rw [zero_add]
        gcongr
        linarith

-- The tail of the Zipf weights from index $m$ is at least $(m + 1)^{-\alpha}/\alpha$.
private theorem tail_lower {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ((m : ℝ) + 1) ^ (-α) / α ≤ ∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α)) := by
  have hsum : Summable fun k : ℕ => (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α)) := by
    have h := (Real.summable_nat_rpow (p := -(1 + α))).2 (by linarith)
    have h2 := (summable_nat_add_iff (m + 1)).2 h
    refine h2.congr fun k => ?_
    push_cast; ring_nf
  set c : ℕ → ℝ := fun k => (((k + m : ℕ) : ℝ) + 1) ^ (-α) with hc
  have hpart : ∀ N, (c 0 - c N) / α ≤ ∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α)) := by
    intro N
    refine le_trans ?_ (hsum.sum_le_tsum (range N) fun k _ => by positivity)
    rw [← Finset.sum_range_sub' c N, Finset.sum_div]
    refine sum_le_sum fun k _ => ?_
    have hx : (0 : ℝ) < ((k + m : ℕ) : ℝ) + 1 := by positivity
    have h := (rpow_step hα hx).2
    have e : (((k + 1 + m : ℕ) : ℝ)) + 1 = ((k + m : ℕ) : ℝ) + 1 + 1 := by push_cast; ring
    simp only [hc, e]
    exact h
  have hlim : Tendsto (fun N => (c 0 - c N) / α) atTop (𝓝 ((c 0 - 0) / α)) := by
    refine ((tendsto_const_nhds.sub ?_).div_const α)
    have h1 : Tendsto (fun N : ℕ => ((N + m : ℕ) : ℝ) + 1) atTop atTop := by
      refine tendsto_atTop_add_const_right _ 1 ?_
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m)
    exact (tendsto_rpow_neg_atTop hα).comp h1
  have := le_of_tendsto' hlim hpart
  simpa [hc] using this

/-- **Error of the learner that is right exactly on the features it has seen.** For probabilities
$p_k$ of the features $k \in \mathbb{N}$ and $n$ training draws,

$$U_n = \sum_k p_k (1 - p_k)^n.$$

The learner that answers right exactly on the features present among its training draws is a
definition; when the $n$ training draws and the test draw are independent with law $p$, its error,
the probability that the test feature is unseen, is $U_n$.

Source: the learner that memorizes the features it has seen and its error, M. Hutter, *Learning
curve theory*, preprint, 2021, in substance; introduced here, as notation. -/
noncomputable def unseenMass (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, p k * (1 - p k) ^ n

-- One term of the unseen mass is at most $1/(e n)$.
private theorem term_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    x * (1 - x) ^ n ≤ 1 / (Real.exp 1 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
    have h := Real.add_one_le_exp (-x)
    calc (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = Real.exp (-(n * x)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 := Real.mul_exp_neg_le_exp_neg_one (n * x)
  calc x * (1 - x) ^ n ≤ x * Real.exp (-(n * x)) := mul_le_mul_of_nonneg_left h1 hx0
    _ = (n * x * Real.exp (-(n * x))) / n := by field_simp
    _ ≤ Real.exp (-1) / n := by gcongr
    _ = 1 / (Real.exp 1 * n) := by rw [Real.exp_neg]; field_simp

-- A finite indicator sums to the finite sum.
private theorem tsum_indicator_finset (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑' k, (↑S : Set ℕ).indicator f k = ∑ k ∈ S, f k := by
  rw [tsum_eq_sum (s := S) fun k hk => Set.indicator_of_notMem (by simpa using hk) f]
  exact sum_congr rfl fun k hk => Set.indicator_of_mem (by simpa using hk) f

-- The sum off the first $m$ indices is the shifted sum.
private theorem tsum_indicator_compl_range {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    ∑' k, (↑(range m) : Set ℕ)ᶜ.indicator f k = ∑' k, f (k + m) := by
  have h1 := hf.sum_add_tsum_nat_add m
  have h2 : ∑' k, f k = ∑' k, (↑(range m) : Set ℕ).indicator f k +
      ∑' k, (↑(range m) : Set ℕ)ᶜ.indicator f k := by
    rw [← Summable.tsum_add (hf.indicator _) (hf.indicator _)]
    exact tsum_congr fun k => (Set.indicator_self_add_compl_apply _ f k).symm
  rw [tsum_indicator_finset] at h2
  linarith

/-- **For every law $p$ on the natural numbers and $n \ge 1$, the error $U_n$ is at most
$|S|/(e n) + \sum_{k \notin S} p_k$ for every finite set $S$, and at least
$(1 - t)^n \sum_{p_k \le t} p_k$ for $0 \le t \le 1$.** Let $p_k \ge 0$ have sum $1$, let
$n \ge 1$, and let $U_n = \sum_k p_k (1 - p_k)^n$. Then for every finite set $S$ of features

$$U_n \le \frac{|S|}{e n} + \sum_{k \notin S} p_k,$$

and for every $0 \le t \le 1$

$$(1 - t)^n \sum_{k : p_k \le t} p_k \le U_n.$$

Source: the split into frequent and rare features as in M. Hutter, *Learning curve theory*,
preprint, 2021, in substance; derived here: this statement. -/
theorem unseenMass_bounds {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (∀ S : Finset ℕ,
      unseenMass p n ≤ S.card / (Real.exp 1 * n) + ∑' k, (↑S : Set ℕ)ᶜ.indicator p k) ∧
    (∀ t, 0 ≤ t → t ≤ 1 →
      (1 - t) ^ n * ∑' k, {k | p k ≤ t}.indicator p k ≤ unseenMass p n) := by
  have hp1le : ∀ k, p k ≤ 1 := fun k => le_hasSum hp1 k fun j _ => hp0 j
  have hf0 : ∀ k, 0 ≤ p k * (1 - p k) ^ n := fun k =>
    mul_nonneg (hp0 k) (pow_nonneg (by linarith [hp1le k]) n)
  have hfp : ∀ k, p k * (1 - p k) ^ n ≤ p k := fun k =>
    mul_le_of_le_one_right (hp0 k) (pow_le_one₀ (by linarith [hp1le k]) (by linarith [hp0 k]))
  have hs : Summable fun k => p k * (1 - p k) ^ n :=
    Summable.of_nonneg_of_le hf0 hfp hp1.summable
  constructor
  · intro S
    have hsplit : unseenMass p n = ∑' k, (↑S : Set ℕ).indicator (fun k => p k * (1 - p k) ^ n) k +
        ∑' k, (↑S : Set ℕ)ᶜ.indicator (fun k => p k * (1 - p k) ^ n) k := by
      rw [← Summable.tsum_add (hs.indicator _) (hs.indicator _)]
      exact tsum_congr fun k =>
        (Set.indicator_self_add_compl_apply (↑S) (fun k => p k * (1 - p k) ^ n) k).symm
    rw [hsplit, tsum_indicator_finset]
    refine add_le_add ?_ ?_
    · calc ∑ k ∈ S, p k * (1 - p k) ^ n ≤ ∑ _k ∈ S, 1 / (Real.exp 1 * n) :=
            sum_le_sum fun k _ => term_le (hp0 k) (hp1le k) hn
        _ = S.card / (Real.exp 1 * n) := by rw [sum_const, nsmul_eq_mul]; ring
    · exact Summable.tsum_le_tsum (fun k => Set.indicator_le_indicator (hfp k)) (hs.indicator _)
        (hp1.summable.indicator _)
  · intro t ht0 ht1
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) ((hp1.summable.indicator _).mul_left _) hs
    by_cases hk : p k ≤ t
    · rw [Set.indicator_of_mem (show k ∈ {k | p k ≤ t} from hk), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) (hp0 k)
    · rw [Set.indicator_of_notMem (show k ∉ {k | p k ≤ t} from hk), mul_zero]
      exact hf0 k

/-- **For $n + 1$ independent draws $X_0, \dots, X_n$ with a common law $p$ on the natural numbers,
the probability that $X_n$ differs from each of $X_0, \dots, X_{n-1}$ is
$\sum_k p_k (1 - p_k)^n$.** Let $X_0, \dots, X_n$ be independent random variables with values in
$\mathbb{N}$ on a probability space, with $P(X_j = k) = p_k$ for every $j$ and $k$. Then

$$P(X_n \notin \{X_0, \dots, X_{n-1}\}) = \sum_k p_k (1 - p_k)^n,$$

the error on the test draw $X_n$ of the learner that is right exactly on the features among the
training draws $X_0, \dots, X_{n-1}$.

Source: derived here. -/
theorem unseen_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ → ℝ} {n : ℕ} (X : Fin (n + 1) → Ω → ℕ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i k, μ.real (X i ⁻¹' {k}) = p k) :
    μ.real {ω | ∀ i : Fin n, X i.castSucc ω ≠ X (Fin.last n) ω} = unseenMass p n := by
  -- the event, split by the value of the test draw
  set A : ℕ → Set Ω := fun k => X (Fin.last n) ⁻¹' {k} ∩ ⋂ i : Fin n, X i.castSucc ⁻¹' {k}ᶜ
    with hA
  have hset : {ω | ∀ i : Fin n, X i.castSucc ω ≠ X (Fin.last n) ω} = ⋃ k, A k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hA, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  have hmeas : ∀ k, MeasurableSet (A k) := fun k =>
    ((hX _) (measurableSet_singleton k)).inter
      (MeasurableSet.iInter fun i => (hX _) (measurableSet_singleton k).compl)
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun ω hk hl => hkl ?_
    exact hk.1.symm.trans hl.1
  -- each piece by independence
  have hpiece : ∀ k, μ (A k) = μ (X (Fin.last n) ⁻¹' {k}) *
      ∏ i : Fin n, μ (X i.castSucc ⁻¹' {k}ᶜ) := by
    intro k
    set sets : Fin (n + 1) → Set ℕ := fun j => if j = Fin.last n then {k} else {k}ᶜ with hsets
    have h := hind.measure_inter_preimage_eq_mul univ (sets := sets)
      (fun j _ => by
        simp only [hsets]; split_ifs
        · exact measurableSet_singleton k
        · exact (measurableSet_singleton k).compl)
    have hAeq : A k = ⋂ j ∈ (univ : Finset (Fin (n + 1))), X j ⁻¹' sets j := by
      ext ω
      simp only [hA, hsets, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, mem_univ,
        true_imp_iff, Fin.forall_fin_succ']
      simp [Fin.castSucc_ne_last]
      tauto
    rw [hAeq, h, Fin.prod_univ_castSucc, mul_comm]
    simp [hsets, Fin.castSucc_ne_last]
  have hfin : ∀ k, μ (A k) ≠ ⊤ := fun k => measure_ne_top μ _
  rw [hset, measureReal_def, measure_iUnion hdisj hmeas, ENNReal.tsum_toReal_eq hfin]
  refine tsum_congr fun k => ?_
  rw [hpiece, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have h1 : (μ (X (Fin.last n) ⁻¹' {k})).toReal = p k := hlaw _ k
  have h2 : ∀ i : Fin n, (μ (X i.castSucc ⁻¹' {k}ᶜ)).toReal = 1 - p k := by
    intro i
    rw [Set.preimage_compl, ← measureReal_def,
      probReal_compl_eq_one_sub ((hX _) (measurableSet_singleton k)), hlaw]
  rw [h1, Finset.prod_congr rfl fun i _ => h2 i, prod_const, card_univ, Fintype.card_fin]

/-- **Zipf law with exponent $1 + \alpha$.** For a real $\alpha$, the weights

$$p_k = \frac{(k + 1)^{-(1 + \alpha)}}{\sum_j (j + 1)^{-(1 + \alpha)}}, \qquad k \in \mathbb{N},$$

form, for $\alpha > 0$, a law that gives the feature of rank $k + 1$ a probability proportional to
$(k + 1)^{-(1 + \alpha)}$. For $\alpha \le 0$ the series in the denominator diverges, and with
Lean's conventions for a divergent sum and $x/0 = 0$ every weight is $0$.

Source: introduced here, as notation. -/
noncomputable def zipfLaw (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-(1 + α)) / ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(1 + α))

-- The Zipf weights are summable, with a sum between $1$ and $1 + 1/\alpha$.
private theorem zipf_sum {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 + α))) ∧
      1 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + α)) ∧
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + α)) ≤ 1 + 1 / α := by
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 + α))) := by
    have h := (Real.summable_nat_rpow (p := -(1 + α))).2 (by linarith)
    exact ((summable_nat_add_iff 1).2 h).congr fun k => by push_cast; rfl
  refine ⟨hsum, ?_, ?_⟩
  · have h := hsum.le_tsum 0 fun j _ => by positivity
    simpa using h
  · rw [← hsum.sum_add_tsum_nat_add 1]
    have h := tail_upper hα (le_refl 1)
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, Real.one_rpow] at h ⊢
    linarith

/-- **For the Zipf law with exponent $1 + \alpha$, $\alpha > 0$, and every $n \ge 1$, the error
$U_n$ of the learner that is right exactly on the features it has seen lies between
$4^{-\alpha} n^{-\alpha/(1 + \alpha)} / (3 (1 + \alpha))$ and
$(1 + 1/\alpha) n^{-\alpha/(1 + \alpha)}$.** Let $\alpha > 0$, let
$p_k = (k + 1)^{-(1 + \alpha)} / \sum_j (j + 1)^{-(1 + \alpha)}$ for $k \in \mathbb{N}$, and let
$U_n = \sum_k p_k (1 - p_k)^n$. Then $p_k > 0$ for every $k$, the $p_k$ have sum $1$, and for every
$n \ge 1$

$$\frac{4^{-\alpha}}{3 (1 + \alpha)} n^{-\alpha/(1 + \alpha)} \le U_n,$$

$$U_n \le \left(1 + \frac{1}{\alpha}\right) n^{-\alpha/(1 + \alpha)}.$$

Source: M. Hutter, *Learning curve theory*, preprint, 2021, in substance (the rate
$n^{-\alpha/(1 + \alpha)}$); derived here: the explicit constants for every $n \ge 1$. -/
theorem zipf_learning_curve {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k, 0 < zipfLaw α k) ∧ HasSum (zipfLaw α) 1 ∧
    (4 : ℝ) ^ (-α) / (3 * (1 + α)) * (n : ℝ) ^ (-(α / (1 + α))) ≤ unseenMass (zipfLaw α) n ∧
    unseenMass (zipfLaw α) n ≤ (1 + 1 / α) * (n : ℝ) ^ (-(α / (1 + α))) := by
  obtain ⟨hsum, hZ1, hZ2⟩ := zipf_sum hα
  set Z := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + α)) with hZ
  have hZ0 : 0 < Z := by linarith
  have hpos : ∀ k, 0 < zipfLaw α k := fun k => div_pos (by positivity) hZ0
  have hhas : HasSum (zipfLaw α) 1 := by
    have h := hsum.hasSum.div_const Z
    rw [div_self hZ0.ne'] at h
    exact h
  have hsumz : Summable (zipfLaw α) := hhas.summable
  -- shifted tails of the law
  have htail : ∀ m : ℕ, ∑' k, zipfLaw α (k + m) =
      (∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α))) / Z := by
    intro m
    rw [← tsum_div_const]
    rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := 1 + α with hs
  have hs0 : 0 < s := by linarith
  have hinv : 1 / s ≤ 1 := by rw [div_le_one hs0]; linarith
  set r := (n : ℝ) ^ (-(α / s)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hpowr : ((n : ℝ) ^ (1 / s)) ^ (-α) = r := by
    rw [← Real.rpow_mul hn0.le]; congr 1; field_simp
  refine ⟨hpos, hhas, ?_, ?_⟩
  · -- the lower bound, with the threshold $1/(n+1)$
    set t := 1 / ((n : ℝ) + 1) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
    have h := (unseenMass_bounds (fun k => (hpos k).le) hhas hn).2 t ht0 ht1
    -- the factor $(1 - t)^n$ is at least $1/3$
    have hfac : 1 / 3 ≤ (1 - t) ^ n := by
      have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := by
              gcongr; linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      have h2 : 1 - t = (1 + 1 / (n : ℝ))⁻¹ := by rw [ht]; field_simp; ring
      have h3 := Real.exp_one_lt_d9
      rw [h2, inv_pow]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      linarith
    -- the features from index $m' - 1$ on all have probability at most $t$
    set m' := ⌈((n : ℝ) + 1) ^ (1 / s)⌉₊ with hm'
    have hq0 : 0 < ((n : ℝ) + 1) ^ (1 / s) := by positivity
    have hm'1 : 1 ≤ m' := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq0).ne'
    have hm'ge : ((n : ℝ) + 1) ^ (1 / s) ≤ m' := Nat.le_ceil _
    have hcast : (((m' - 1 : ℕ) : ℝ) + 1) = m' := by
      rw [Nat.cast_sub hm'1]; push_cast; ring
    have hsmall : ∀ k, m' - 1 ≤ k → zipfLaw α k ≤ t := by
      intro k hk
      have hk' : (m' : ℝ) ≤ (k : ℝ) + 1 := by
        rw [← hcast]; gcongr
      have hle : ((k : ℝ) + 1) ^ (-s) ≤ t := by
        calc ((k : ℝ) + 1) ^ (-s) ≤ (((n : ℝ) + 1) ^ (1 / s)) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos hq0 (hm'ge.trans hk') (by linarith)
          _ = t := by
              rw [← Real.rpow_mul (by positivity), ht]
              rw [show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one, one_div]
      calc zipfLaw α k = ((k : ℝ) + 1) ^ (-s) / Z := rfl
        _ ≤ ((k : ℝ) + 1) ^ (-s) := div_le_self (by positivity) hZ1
        _ ≤ t := hle
    have hind : ∑' k, (↑(range (m' - 1)) : Set ℕ)ᶜ.indicator (zipfLaw α) k ≤
        ∑' k, {k | zipfLaw α k ≤ t}.indicator (zipfLaw α) k := by
      refine Summable.tsum_le_tsum (fun k => ?_) (hsumz.indicator _) (hsumz.indicator _)
      refine Set.indicator_le_indicator_of_subset (fun k hk => ?_) (fun k => (hpos k).le) k
      simp only [Set.mem_compl_iff, Finset.mem_coe, mem_range, not_lt] at hk
      exact hsmall k hk
    rw [tsum_indicator_compl_range hsumz, htail] at hind
    have hlow := tail_lower hα (m' - 1)
    rw [hcast] at hlow
    -- $m' \le 4 n^{1/s}$
    have hm'le : (m' : ℝ) ≤ 4 * (n : ℝ) ^ (1 / s) := by
      have h1 := Nat.ceil_lt_add_one hq0.le
      have h2 : 1 ≤ ((n : ℝ) + 1) ^ (1 / s) := Real.one_le_rpow (by linarith) (by positivity)
      have h3 : ((n : ℝ) + 1) ^ (1 / s) ≤ 2 * (n : ℝ) ^ (1 / s) := by
        calc ((n : ℝ) + 1) ^ (1 / s) ≤ (2 * (n : ℝ)) ^ (1 / s) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (1 / s) * (n : ℝ) ^ (1 / s) := Real.mul_rpow (by norm_num) hn0.le
          _ ≤ 2 * (n : ℝ) ^ (1 / s) := by
              gcongr
              calc (2 : ℝ) ^ (1 / s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv
                _ = 2 := Real.rpow_one 2
      linarith
    have hm'α : (4 : ℝ) ^ (-α) * r ≤ (m' : ℝ) ^ (-α) := by
      have hm'0 : (0 : ℝ) < m' := by exact_mod_cast hm'1
      calc (4 : ℝ) ^ (-α) * r = (4 * (n : ℝ) ^ (1 / s)) ^ (-α) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), hpowr]
        _ ≤ (m' : ℝ) ^ (-α) := Real.rpow_le_rpow_of_nonpos hm'0 hm'le (by linarith)
    have hc0 : 0 ≤ (4 : ℝ) ^ (-α) * r := by positivity
    have hT : (4 : ℝ) ^ (-α) * r / α / (1 + 1 / α) ≤
        (∑' k : ℕ, (((k + (m' - 1) : ℕ) : ℝ) + 1) ^ (-(1 + α))) / Z := by
      calc (4 : ℝ) ^ (-α) * r / α / (1 + 1 / α) ≤ (4 : ℝ) ^ (-α) * r / α / Z := by
            gcongr
        _ ≤ (m' : ℝ) ^ (-α) / α / Z := by gcongr
        _ ≤ _ := by gcongr
    have hS0 : 0 ≤ ∑' k, {k | zipfLaw α k ≤ t}.indicator (zipfLaw α) k :=
      tsum_nonneg fun k => Set.indicator_nonneg (fun k _ => (hpos k).le) k
    have heq : (4 : ℝ) ^ (-α) / (3 * (1 + α)) * r =
        1 / 3 * ((4 : ℝ) ^ (-α) * r / α / (1 + 1 / α)) := by
      field_simp
      ring
    rw [heq]
    calc 1 / 3 * ((4 : ℝ) ^ (-α) * r / α / (1 + 1 / α))
        ≤ (1 - t) ^ n * ∑' k, {k | zipfLaw α k ≤ t}.indicator (zipfLaw α) k := by
          gcongr
          exact hT.trans hind
      _ ≤ unseenMass (zipfLaw α) n := h
  · -- the upper bound, with the first $m = \lceil n^{1/s} \rceil$ features
    set m := ⌈(n : ℝ) ^ (1 / s)⌉₊ with hm
    have hq0 : 0 < (n : ℝ) ^ (1 / s) := by positivity
    have hq1 : 1 ≤ (n : ℝ) ^ (1 / s) := Real.one_le_rpow hn1 (by positivity)
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq0).ne'
    have hmge : (n : ℝ) ^ (1 / s) ≤ m := Nat.le_ceil _
    have hmle : (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 / s) := by
      have := Nat.ceil_lt_add_one hq0.le
      linarith
    have h := (unseenMass_bounds (fun k => (hpos k).le) hhas hn).1 (range m)
    rw [tsum_indicator_compl_range hsumz m, htail m, card_range] at h
    have ht := tail_upper hα hm1
    have hmα : (m : ℝ) ^ (-α) ≤ r := by
      rw [← hpowr]; exact Real.rpow_le_rpow_of_nonpos hq0 hmge (by linarith)
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hfirst : (m : ℝ) / (Real.exp 1 * n) ≤ r := by
      have hq : (n : ℝ) ^ (1 / s) / n = r := by
        rw [hr, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
        congr 1; field_simp; ring
      rw [div_le_iff₀ (by positivity)]
      calc (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 / s) := hmle
        _ = 2 * (r * n) := by rw [← hq]; field_simp
        _ ≤ Real.exp 1 * (r * n) := by gcongr
        _ = r * (Real.exp 1 * n) := by ring
    have htail' : (∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α))) / Z ≤ r / α := by
      have hT0 : 0 ≤ ∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α)) :=
        tsum_nonneg fun k => by positivity
      calc (∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α))) / Z
          ≤ ∑' k : ℕ, (((k + m : ℕ) : ℝ) + 1) ^ (-(1 + α)) := div_le_self hT0 hZ1
        _ ≤ (m : ℝ) ^ (-α) / α := ht
        _ ≤ r / α := by gcongr
    calc unseenMass (zipfLaw α) n ≤ r + r / α := by linarith
      _ = (1 + 1 / α) * r := by ring

end Cslib.MachineLearning.ZipfLearningCurve
