/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateNash
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.StackelbergCommitment

/-!
# Small-support approximate Nash equilibria

Lipton, Markakis and Mehta's theorem: in a bimatrix game with payoffs in `[0, 1]` and at most
`n` strategies per player, for every Nash equilibrium `(x, y)`, every `ε > 0` and every positive
integer `k ≥ 12 ln n / ε²`, some multisets of `k` rows and `k` columns, drawn from the supports
of `x` and `y`, have uniform distributions that form an `ε`-approximate Nash equilibrium.

## Main results

* `exists_multiset_isAdditiveApproxBimatrixNash`: the theorem.

## Implementation notes

Sample `k` columns independently from `y`. For a row `i`, the `k` payoffs `A i` of the sampled
columns are independent, lie in `[0, 1]` and have mean `(A y)ᵢ`, so by Hoeffding's inequality
(`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun` with
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) their average is at least `ε / 2` above or below
`(A y)ᵢ` with probability at most `exp (-k ε² / 2) ≤ n⁻⁶` each. These at most `2 n` tail events and
the null event that a sample lies outside the support of `y` leave some samples for which every
row's payoff against their uniform distribution `ŷ` is within `ε / 2` of its payoff against `y`. The
same holds for rows sampled from `x` and the columns of `B`. Every row in the support of `x` is a
best response to `y`, so the sampled rows earn at least `xᵀ A y - ε / 2` against `ŷ`, while no row
earns more than `xᵀ A y + ε / 2`; the column player is treated alike. For `n ≤ 1` the game has one
profile, which is a Nash equilibrium.

## References

* T. Roughgarden, *Complexity theory, game theory, and economics: the Barbados lectures*,
  Foundations and Trends in Theoretical Computer Science 14 (2020); numbering of
  arXiv:1801.00734v3 (the version read): §1.4.1, Theorem 1.15 and its proof idea.
* Y. Mansour, *Computational game theory*, Tel Aviv University, Spring 2003/04, Lecture 5 (scribe
  notes by N. Sharkov and I. Nabriski) (the version read): Theorem 5.1.
* É. Tardos and V. V. Vazirani, *Basic solution concepts and computational issues*, in
  *Algorithmic Game Theory*, Cambridge University Press (2007), 3–28 (the version read: the chapter
  as posted by Tardos): Exercise 1.6, which poses an $O(\log n)$ form without proof.
* R. J. Lipton, E. Markakis and A. Mehta, *Playing large games using simple strategies*, EC 2003
  (not read).
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.SmallSupportApproxNash

open Convexity Finset MeasureTheory ProbabilityTheory
open LemkeHowsonWanted (bilinPayoff IsBimatrixNash isBimatrixNash_iff_forall_pure_deviation_le
  bilinPayoff_eq_left bilinPayoff_eq_right)

section Sampling

variable {M N : Type*} [Fintype M] [Fintype N]

-- Some `k` samples from the support of `y` give every row of `C` a total payoff within `k ε / 2`
-- of `k` times its payoff against `y`, when the `2 |M|` Hoeffding bounds add up to less than `1`.
private theorem exists_samples (C : M → N → ℝ) (hC : ∀ i j, C i j ∈ Set.Icc (0 : ℝ) 1)
    (y : StdSimplex ℝ N) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hsum : 2 * Fintype.card M * Real.exp (-(k * ε ^ 2 / 2)) < 1) :
    ∃ s : Fin k → N, (∀ t, 0 < y.weights (s t)) ∧
      ∀ i, |∑ t, C i (s t) - k * ∑ j, C i j * y.weights j| < k * ε / 2 := by
  classical
  let _ : MeasurableSpace N := ⊤
  -- The distribution of one sample.
  obtain ⟨p, hp⟩ : ∃ p : PMF N, ∀ j, p j = ENNReal.ofReal (y.weights j) :=
    ⟨PMF.ofFintype (fun j => ENNReal.ofReal (y.weights j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => y.weights_nonneg j), y.total_of_fintype,
        ENNReal.ofReal_one]), fun j => PMF.ofFintype_apply _ _⟩
  have hpj : ∀ j, (p j).toReal = y.weights j := fun j => by
    rw [hp, ENNReal.toReal_ofReal (y.weights_nonneg j)]
  obtain ⟨P, hP⟩ : ∃ P : Measure (Fin k → N), P = Measure.pi fun _ => p.toMeasure := ⟨_, rfl⟩
  have : IsProbabilityMeasure P := hP ▸ inferInstance
  have hmeas : ∀ (f : N → ℝ) (t : Fin k), Measurable fun ω : Fin k → N => f (ω t) := fun f t =>
    (Measurable.of_discrete (f := f)).comp (measurable_pi_apply t)
  have heval : ∀ t : Fin k, MeasurePreserving (Function.eval t) P p.toMeasure := fun t => by
    rw [hP]
    exact measurePreserving_eval (μ := fun _ : Fin k => p.toMeasure) t
  -- The mean of a function of one sample.
  have hmean : ∀ (f : N → ℝ) (t : Fin k), ∫ ω, f (ω t) ∂P = ∑ j, f j * y.weights j := by
    intro f t
    rw [← integral_map (measurable_pi_apply t).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable, (heval t).map_eq,
      PMF.integral_eq_sum]
    simp [hpj, mul_comm]
  -- Hoeffding's inequality for the upper tail of a function of the samples with values in
  -- `[0, 1]`.
  have hupper : ∀ f : N → ℝ, (∀ j, f j ∈ Set.Icc (0 : ℝ) 1) →
      P.real {ω | k * ε / 2 ≤ ∑ t, (f (ω t) - ∑ j, f j * y.weights j)} ≤
        Real.exp (-(k * ε ^ 2 / 2)) := by
    intro f hf
    have hind : iIndepFun (fun (t : Fin k) (ω : Fin k → N) =>
        f (ω t) - ∑ j, f j * y.weights j) P := by
      rw [hP]
      exact iIndepFun_pi (μ := fun _ : Fin k => p.toMeasure)
        (X := fun _ a => f a - ∑ j, f j * y.weights j)
        (fun _ => (Measurable.of_discrete).aemeasurable)
    have hsub : ∀ t ∈ (univ : Finset (Fin k)),
        HasSubgaussianMGF (fun ω => f (ω t) - ∑ j, f j * y.weights j)
          ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := by
      intro t _
      have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω => f (ω t)) (a := 0) (b := 1)
        (hmeas f t).aemeasurable (ae_of_all _ fun ω => hf (ω t))
      rwa [hmean f t] at h
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub (ε := k * ε / 2)
      (by positivity)
    refine h.trans (le_of_eq ?_)
    congr 1
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    field_simp
    ring
  -- The bad events: a row's total payoff is `k ε / 2` too high or too low, or a sample lies
  -- outside the support of `y`.
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : M → Set (Fin k → N),
      E₁ = fun i => {ω | k * ε / 2 ≤ ∑ t, (C i (ω t) - ∑ j, C i j * y.weights j)} := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : M → Set (Fin k → N),
      E₂ = fun i => {ω | k * ε / 2 ≤
        ∑ t, ((1 - C i (ω t)) - ∑ j, (1 - C i j) * y.weights j)} := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E₃ : Fin k → Set (Fin k → N),
      E₃ = fun t => {ω | y.weights (ω t) = 0} := ⟨_, rfl⟩
  have h₁ : ∀ i, P.real (E₁ i) ≤ Real.exp (-(k * ε ^ 2 / 2)) := fun i => by
    rw [hE₁]
    exact hupper (C i) (hC i)
  have h₂ : ∀ i, P.real (E₂ i) ≤ Real.exp (-(k * ε ^ 2 / 2)) := fun i => by
    rw [hE₂]
    refine hupper (fun j => 1 - C i j) fun j => ?_
    obtain ⟨h0, h1⟩ := hC i j
    exact ⟨by linarith, by linarith⟩
  have h₃ : ∀ t, P.real (E₃ t) = 0 := by
    intro t
    rw [hE₃, measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    beta_reduce
    have hpre : {ω : Fin k → N | y.weights (ω t) = 0} =
        Function.eval t ⁻¹' {j | y.weights j = 0} := rfl
    rw [hpre, (heval t).measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet,
      p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete, Set.disjoint_left]
    intro j hj hj0
    rw [PMF.mem_support_iff, hp, show y.weights j = 0 from hj0, ENNReal.ofReal_zero] at hj
    exact hj rfl
  have hbad : P.real ((⋃ i, E₁ i) ∪ (⋃ i, E₂ i) ∪ ⋃ t, E₃ t) < 1 := by
    calc P.real ((⋃ i, E₁ i) ∪ (⋃ i, E₂ i) ∪ ⋃ t, E₃ t)
        ≤ (∑ i, P.real (E₁ i) + ∑ i, P.real (E₂ i)) + ∑ t, P.real (E₃ t) := by
          refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
          · exact (measureReal_union_le _ _).trans (add_le_add
              (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _))
          · exact measureReal_iUnion_fintype_le _
      _ ≤ (∑ _i : M, Real.exp (-(k * ε ^ 2 / 2)) + ∑ _i : M, Real.exp (-(k * ε ^ 2 / 2))) +
            ∑ _t : Fin k, (0 : ℝ) :=
          add_le_add (add_le_add (sum_le_sum fun i _ => h₁ i) (sum_le_sum fun i _ => h₂ i))
            (le_of_eq (sum_congr rfl fun t _ => h₃ t))
      _ = 2 * Fintype.card M * Real.exp (-(k * ε ^ 2 / 2)) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_zero, add_zero]
          ring
      _ < 1 := hsum
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ (⋃ i, E₁ i) ∪ (⋃ i, E₂ i) ∪ ⋃ t, E₃ t := by
    by_contra h
    push Not at h
    rw [Set.eq_univ_of_forall h, probReal_univ] at hbad
    exact lt_irrefl _ hbad
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  obtain ⟨⟨hhi, hlo⟩, hsupp⟩ := hω
  refine ⟨ω, fun t => lt_of_le_of_ne (y.weights_nonneg _) (Ne.symm ?_), fun i => ?_⟩
  · have := hsupp t
    rwa [hE₃] at this
  have h1 : ¬ k * ε / 2 ≤ ∑ t, (C i (ω t) - ∑ j, C i j * y.weights j) := by
    have := hhi i
    rwa [hE₁] at this
  have h2 : ¬ k * ε / 2 ≤ ∑ t, ((1 - C i (ω t)) - ∑ j, (1 - C i j) * y.weights j) := by
    have := hlo i
    rwa [hE₂] at this
  push Not at h1 h2
  have hsum1 : ∑ t, (C i (ω t) - ∑ j, C i j * y.weights j) =
      ∑ t, C i (ω t) - k * ∑ j, C i j * y.weights j := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ t, ((1 - C i (ω t)) - ∑ j, (1 - C i j) * y.weights j) =
      k * ∑ j, C i j * y.weights j - ∑ t, C i (ω t) := by
    have hm' : ∑ j, (1 - C i j) * y.weights j = 1 - ∑ j, C i j * y.weights j := by
      simp only [sub_mul, one_mul, sum_sub_distrib, y.total_of_fintype]
    rw [hm']
    simp only [sub_sub_sub_cancel_left, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum1] at h1
  rw [hsum2] at h2
  rw [abs_lt]
  constructor <;> linarith

end Sampling

section Strategies

variable {K L : Type*} [Fintype K] [Fintype L]

-- The payoff of a pure row against a mixed column.
private theorem bilinPayoff_single_left (C : K → L → ℝ) (k : K) (y : StdSimplex ℝ L) :
    bilinPayoff C (StdSimplex.single k) y = ∑ l, C k l * y.weights l := by
  classical
  simp [bilinPayoff, Finsupp.single_apply]

-- Summing against the multiplicities of a sample is summing over the sample.
private theorem sum_mul_count [DecidableEq L] {k : ℕ} (s : Fin k → L) (f : L → ℝ) :
    ∑ l, f l * ((univ.val.map s).count l : ℝ) = ∑ t, f (s t) := by
  rw [← sum_fiberwise univ s (fun t => f (s t))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul, mul_comm,
    Multiset.count_map]
  congr 2
  rw [← Finset.filter_val, Finset.card_val]
  congr 1
  ext t
  simp [eq_comm]

-- In a Nash equilibrium every row in the support of `x` is a best response to `y`.
private theorem row_eq_of_pos {M N : Type*} [Fintype M] [Fintype N] {A B : M → N → ℝ}
    {x : StdSimplex ℝ M} {y : StdSimplex ℝ N} (hxy : IsBimatrixNash A B x y) {i : M}
    (hi : 0 < x.weights i) : ∑ j, A i j * y.weights j = bilinPayoff A x y := by
  have hle : ∀ i, ∑ j, A i j * y.weights j ≤ bilinPayoff A x y := fun i => by
    rw [← bilinPayoff_single_left]
    exact ((isBimatrixNash_iff_forall_pure_deviation_le A B x y).1 hxy).1 i
  refine le_antisymm (hle i) ?_
  by_contra hlt
  push Not at hlt
  have hsum : bilinPayoff A x y < ∑ i, x.weights i * bilinPayoff A x y := by
    calc bilinPayoff A x y = ∑ i, x.weights i * ∑ j, A i j * y.weights j := bilinPayoff_eq_left ..
      _ < ∑ i, x.weights i * bilinPayoff A x y :=
          sum_lt_sum (fun i' _ => mul_le_mul_of_nonneg_left (hle i') (x.weights_nonneg i'))
            ⟨i, mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
  rw [← sum_mul, x.total_of_fintype, one_mul] at hsum
  exact lt_irrefl _ hsum

-- In a Nash equilibrium every column in the support of `y` is a best response to `x`.
private theorem col_eq_of_pos {M N : Type*} [Fintype M] [Fintype N] {A B : M → N → ℝ}
    {x : StdSimplex ℝ M} {y : StdSimplex ℝ N} (hxy : IsBimatrixNash A B x y) {j : N}
    (hj : 0 < y.weights j) : ∑ i, x.weights i * B i j = bilinPayoff B x y := by
  have hle : ∀ j, ∑ i, x.weights i * B i j ≤ bilinPayoff B x y := fun j => by
    rw [← bilinPayoff_single_right]
    exact ((isBimatrixNash_iff_forall_pure_deviation_le A B x y).1 hxy).2 j
  refine le_antisymm (hle j) ?_
  by_contra hlt
  push Not at hlt
  have hsum : bilinPayoff B x y < ∑ j, y.weights j * bilinPayoff B x y := by
    calc bilinPayoff B x y = ∑ j, y.weights j * ∑ i, x.weights i * B i j :=
          bilinPayoff_eq_right ..
      _ < ∑ j, y.weights j * bilinPayoff B x y :=
          sum_lt_sum (fun j' _ => mul_le_mul_of_nonneg_left (hle j') (y.weights_nonneg j'))
            ⟨j, mem_univ j, mul_lt_mul_of_pos_left hlt hj⟩
  rw [← sum_mul, y.total_of_fintype, one_mul] at hsum
  exact lt_irrefl _ hsum

-- On at most one pure strategy, the weight of the support is everything.
private theorem sum_eq_of_card_le_one (x : StdSimplex ℝ K) (hK : Fintype.card K ≤ 1) {k : K}
    (f : K → ℝ) : ∑ k', x.weights k' * f k' = f k := by
  have hsub : ∀ k' : K, k' = k := fun k' => Fintype.card_le_one_iff.1 hK k' k
  have huniv : (univ : Finset K) = {k} := by
    ext k'
    simp [hsub k']
  have hx : x.weights k = 1 := by
    have := x.total_of_fintype
    rwa [huniv, sum_singleton] at this
  rw [huniv, sum_singleton, hx, one_mul]

end Strategies

variable {M N : Type*} [Fintype M] [Fintype N]

-- Samples from the support of `x` with accurate column payoffs, and from the support of `y`
-- with accurate row payoffs.
private theorem exists_good_samples (C : M → N → ℝ) (hC : ∀ i j, C i j ∈ Set.Icc (0 : ℝ) 1)
    (y : StdSimplex ℝ N) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hM : Fintype.card M ≤ n)
    (hN : Fintype.card N ≤ n) {k : ℕ} (hk : 0 < k) (hkn : 12 * Real.log n / ε ^ 2 ≤ k) :
    ∃ s : Fin k → N, (∀ t, 0 < y.weights (s t)) ∧
      ∀ i, |∑ t, C i (s t) - k * ∑ j, C i j * y.weights j| ≤ k * ε / 2 := by
  rcases le_or_gt n 1 with hn | hn
  · -- One column: the sample repeats it.
    obtain ⟨j₀, hj₀⟩ := y.support_weights_nonempty
    replace hj₀ : 0 < y.weights j₀ :=
      (y.weights_nonneg j₀).lt_of_ne' (Finsupp.mem_support_iff.1 hj₀)
    refine ⟨fun _ => j₀, fun _ => hj₀, fun i => ?_⟩
    have h := sum_eq_of_card_le_one y (hN.trans hn) (k := j₀) (fun j => C i j)
    have h' : ∑ j, C i j * y.weights j = C i j₀ := by
      rw [← h]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, abs_zero]
    positivity
  · -- Hoeffding's inequality and the union bound.
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hkε : 6 * Real.log n ≤ k * ε ^ 2 / 2 := by
      have hε2 : 0 < ε ^ 2 := by positivity
      rw [div_le_iff₀ hε2] at hkn
      linarith
    have hexp : Real.exp (-(k * ε ^ 2 / 2)) ≤ ((n : ℝ) ^ 6)⁻¹ := by
      calc Real.exp (-(k * ε ^ 2 / 2)) ≤ Real.exp (-(6 * Real.log n)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ((n : ℝ) ^ 6)⁻¹ := by
            rw [Real.exp_neg, show (6 : ℝ) * Real.log n = ((6 : ℕ) : ℝ) * Real.log n by norm_num,
              Real.exp_nat_mul, Real.exp_log hnpos]
    have hsum : 2 * Fintype.card M * Real.exp (-(k * ε ^ 2 / 2)) < 1 := by
      have hM' : (Fintype.card M : ℝ) ≤ n := by exact_mod_cast hM
      calc 2 * (Fintype.card M : ℝ) * Real.exp (-(k * ε ^ 2 / 2))
          ≤ 2 * n * ((n : ℝ) ^ 6)⁻¹ := by
            gcongr
        _ = 2 * ((n : ℝ) ^ 5)⁻¹ := by
            field_simp
        _ < 1 := by
            have : (32 : ℝ) ≤ (n : ℝ) ^ 5 := by
              calc (32 : ℝ) = 2 ^ 5 := by norm_num
                _ ≤ (n : ℝ) ^ 5 := by gcongr
            rw [mul_inv_lt_iff₀ (by positivity)]
            linarith
    obtain ⟨s, hs, hacc⟩ := exists_samples C hC y hk hε hsum
    exact ⟨s, hs, fun i => (hacc i).le⟩

/-- **Lipton–Markakis–Mehta small-support approximate equilibria.** Let $(A, B)$ be a bimatrix
game on finite strategy sets $M$ and $N$ with at most $n$ strategies each and all payoffs in
$[0, 1]$, let $(x^*, y^*)$ be a Nash equilibrium of it, and let $\varepsilon > 0$. Then for every
positive integer $k \ge 12 \ln n / \varepsilon^2$ there are multisets $m_1$ of rows and $m_2$ of
columns, each of size $k$ and drawn from the supports of $x^*$ and $y^*$, such that the uniform
distributions on $m_1$ and $m_2$, with weights $\mathrm{count}/k$, form an $\varepsilon$-approximate
Nash equilibrium.

Here approximate equilibria are additive (`IsAdditiveApproxBimatrixNash`), and Nash equilibria are
`IsBimatrixNash`.

Source's version: Roughgarden states it for $n \times n$ games with $O((\log n)/\varepsilon^2)$
samples, notes that padding reduces strategy sets of different sizes to this case (footnote 27),
and proves it by sampling from an exact Nash equilibrium, by Chernoff bounds for the payoff of each
pure strategy against the sampled strategy of the other player, within $\varepsilon/2$, and by the
best-response property of the strategies in the support.
Mansour's Lecture 5, Theorem 5.1 and its proof, uses sampling, a concentration bound for
payoffs in $[0,1]$, and a union bound to obtain an approximate equilibrium with small support.
The multisets here have exactly $k$ entries; each resulting strategy uses at most $k$ distinct
pure strategies. The estimate below gives $12\ln n/\varepsilon^2$ as a sufficient threshold
for $k$. Tardos and Vazirani's Exercise 1.6 asks for uniform multisets of size $O(\log n)$
for fixed $\varepsilon$ and nonnegative payoffs, with the gain from deviating measured relative
to the maximum payoff. Roughgarden credits Lipton, Markakis and Mehta (EC 2003, not read).
Here the proof follows Roughgarden's route, with Hoeffding's inequality at accuracy $\varepsilon/2$
and a union bound over at most $2n$ tail events for each player; the case $n \le 1$ is derived here.

Source: T. Roughgarden, *Complexity theory, game theory, and economics: the Barbados lectures*,
Foundations and Trends in Theoretical Computer Science 14(3–4) (2020), 222–407; numbering of
arXiv:1801.00734v3 (the version read), <https://arxiv.org/abs/1801.00734>: §1.4.1, Theorem 1.15
and its proof idea (pp. 20–21). Y. Mansour, *Computational game theory*, Tel Aviv University,
Spring 2003/04, Lecture 5, scribe notes by N. Sharkov and I. Nabriski (the version read),
<https://www.cs.tau.ac.il/~mansour/course_games/scribe/lecture5.pdf>: Theorem 5.1 (p. 6).
É. Tardos and V. V. Vazirani, *Basic solution concepts and computational issues*, in N. Nisan,
T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
University Press (2007), 3–28 (the version read: the chapter as posted by Tardos,
<https://www.cs.cornell.edu/~eva/agtchap1.pdf>): Exercise 1.6 (p. 27). -/
public theorem exists_multiset_isAdditiveApproxBimatrixNash [DecidableEq M] [DecidableEq N]
    (A B : M → N → ℝ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1)
    (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) (hxy : IsBimatrixNash A B x y) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hM : Fintype.card M ≤ n) (hN : Fintype.card N ≤ n) {k : ℕ}
    (hk : 0 < k) (hkn : 12 * Real.log n / ε ^ 2 ≤ k) :
    ∃ (m₁ : Multiset M) (m₂ : Multiset N), Multiset.card m₁ = k ∧ Multiset.card m₂ = k ∧
      (∀ i ∈ m₁, 0 < x.weights i) ∧ (∀ j ∈ m₂, 0 < y.weights j) ∧
      ∃ (x' : StdSimplex ℝ M) (y' : StdSimplex ℝ N),
        (∀ i, x'.weights i = m₁.count i / k) ∧ (∀ j, y'.weights j = m₂.count j / k) ∧
        IsAdditiveApproxBimatrixNash ε A B x' y' := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- Rows sampled from `x`, accurate for every column of `B`, and columns sampled from `y`,
  -- accurate for every row of `A`.
  obtain ⟨s₁, hs₁, hacc₁⟩ := exists_good_samples (fun j i => B i j) (fun j i => hB i j) x hε hN hM
    hk hkn
  obtain ⟨s₂, hs₂, hacc₂⟩ := exists_good_samples A hA y hε hM hN hk hkn
  set m₁ : Multiset M := univ.val.map s₁ with hm₁
  set m₂ : Multiset N := univ.val.map s₂ with hm₂
  have hcard₁ : Multiset.card m₁ = k := by simp [hm₁]
  have hcard₂ : Multiset.card m₂ = k := by simp [hm₂]
  have hcount₁ : ∑ i, (m₁.count i : ℝ) / k = 1 := by
    have := sum_mul_count s₁ (fun _ => (1 : ℝ))
    simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [← sum_div, hm₁, this, div_self hkR.ne']
  have hcount₂ : ∑ j, (m₂.count j : ℝ) / k = 1 := by
    have := sum_mul_count s₂ (fun _ => (1 : ℝ))
    simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [← sum_div, hm₂, this, div_self hkR.ne']
  set x' := StdSimplex.ofWeights (fun i => (m₁.count i : ℝ) / k) (fun i => by positivity) hcount₁
  set y' := StdSimplex.ofWeights (fun j => (m₂.count j : ℝ) / k) (fun j => by positivity) hcount₂
  have hx' : ∀ i, x'.weights i = m₁.count i / k := StdSimplex.ofWeights_weights _ _ _
  have hy' : ∀ j, y'.weights j = m₂.count j / k := StdSimplex.ofWeights_weights _ _ _
  refine ⟨m₁, m₂, hcard₁, hcard₂, fun i hi => ?_, fun j hj => ?_, x', y', hx', hy', ?_⟩
  · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hi
    exact hs₁ t
  · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hj
    exact hs₂ t
  -- Payoffs against the uniform distributions, as averages over the samples.
  have hrow : ∀ i, bilinPayoff A (StdSimplex.single i) y' = (∑ t, A i (s₂ t)) / k := fun i => by
    rw [bilinPayoff_single_left, ← sum_mul_count s₂ (A i), sum_div]
    exact sum_congr rfl fun j _ => by rw [hy', mul_div_assoc]
  have hcol : ∀ j, bilinPayoff B x' (StdSimplex.single j) = (∑ t, B (s₁ t) j) / k := fun j => by
    rw [bilinPayoff_single_right, ← sum_mul_count s₁ (fun i => B i j), sum_div]
    exact sum_congr rfl fun i _ => by rw [hx']; ring
  have hvalA : bilinPayoff A x' y' = (∑ t, (∑ u, A (s₁ t) (s₂ u)) / k) / k := by
    rw [bilinPayoff_eq_left]
    have : ∀ i, ∑ j, A i j * y'.weights j = (∑ u, A i (s₂ u)) / k := fun i => by
      rw [← hrow, bilinPayoff_single_left]
    simp only [this]
    rw [← sum_mul_count s₁ (fun i => (∑ u, A i (s₂ u)) / k), sum_div]
    exact sum_congr rfl fun i _ => by rw [hx']; ring
  have hvalB : bilinPayoff B x' y' = (∑ u, (∑ t, B (s₁ t) (s₂ u)) / k) / k := by
    rw [bilinPayoff_eq_right]
    have : ∀ j, ∑ i, x'.weights i * B i j = (∑ t, B (s₁ t) j) / k := fun j => by
      rw [← hcol, bilinPayoff_single_right]
    simp only [this]
    rw [← sum_mul_count s₂ (fun j => (∑ t, B (s₁ t) j) / k), sum_div]
    exact sum_congr rfl fun j _ => by rw [hy']; ring
  -- Accuracy of the averages.
  have hA' : ∀ i, |(∑ t, A i (s₂ t)) / k - ∑ j, A i j * y.weights j| ≤ ε / 2 := fun i => by
    have h := hacc₂ i
    rw [show (∑ t, A i (s₂ t)) / k - ∑ j, A i j * y.weights j =
      (∑ t, A i (s₂ t) - k * ∑ j, A i j * y.weights j) / k by field_simp, abs_div,
      abs_of_pos hkR, div_le_iff₀ hkR]
    linarith
  have hB' : ∀ j, |(∑ t, B (s₁ t) j) / k - ∑ i, x.weights i * B i j| ≤ ε / 2 := fun j => by
    have h := hacc₁ j
    have hsw : ∑ i, B i j * x.weights i = ∑ i, x.weights i * B i j :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [hsw] at h
    rw [show (∑ t, B (s₁ t) j) / k - ∑ i, x.weights i * B i j =
      (∑ t, B (s₁ t) j - k * ∑ i, x.weights i * B i j) / k by field_simp, abs_div,
      abs_of_pos hkR, div_le_iff₀ hkR]
    linarith
  -- Best responses of the Nash equilibrium.
  obtain ⟨hNA, hNB⟩ := (isBimatrixNash_iff_forall_pure_deviation_le A B x y).1 hxy
  have hleA : ∀ i, ∑ j, A i j * y.weights j ≤ bilinPayoff A x y := fun i => by
    rw [← bilinPayoff_single_left]; exact hNA i
  have hleB : ∀ j, ∑ i, x.weights i * B i j ≤ bilinPayoff B x y := fun j => by
    rw [← bilinPayoff_single_right]; exact hNB j
  refine ⟨hε.le, fun i => ?_, fun j => ?_⟩
  · -- The sampled rows earn at least `xᵀ A y - ε / 2`, and no row more than `xᵀ A y + ε / 2`.
    have hlow : bilinPayoff A x y - ε / 2 ≤ bilinPayoff A x' y' := by
      rw [hvalA, le_div_iff₀ hkR]
      calc (bilinPayoff A x y - ε / 2) * k = ∑ _t : Fin k, (bilinPayoff A x y - ε / 2) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ t, (∑ u, A (s₁ t) (s₂ u)) / k := sum_le_sum fun t _ => by
            have h := (abs_le.1 (hA' (s₁ t))).1
            rw [row_eq_of_pos hxy (hs₁ t)] at h
            linarith
    have hhigh : bilinPayoff A (StdSimplex.single i) y' ≤ bilinPayoff A x y + ε / 2 := by
      rw [hrow]
      have h := (abs_le.1 (hA' i)).2
      linarith [hleA i]
    linarith
  · have hlow : bilinPayoff B x y - ε / 2 ≤ bilinPayoff B x' y' := by
      rw [hvalB, le_div_iff₀ hkR]
      calc (bilinPayoff B x y - ε / 2) * k = ∑ _u : Fin k, (bilinPayoff B x y - ε / 2) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u, (∑ t, B (s₁ t) (s₂ u)) / k := sum_le_sum fun u _ => by
            have h := (abs_le.1 (hB' (s₂ u))).1
            rw [col_eq_of_pos hxy (hs₂ u)] at h
            linarith
    have hhigh : bilinPayoff B x' (StdSimplex.single j) ≤ bilinPayoff B x y + ε / 2 := by
      rw [hcol]
      have h := (abs_le.1 (hB' j)).2
      linarith [hleB j]
    linarith

end MathlibExt.GameTheory.SmallSupportApproxNash
