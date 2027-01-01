/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.RandomPermutation
public import MathlibExt.Probability.Concentration.McDiarmidPi
public import MathlibExt.Probability.HoeffdingBounded
public import MathlibExt.Probability.Sampling.SimpleRandomSampling
public import MathlibExt.Probability.Sampling.WithoutReplacement
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
public import MathlibExt.Probability.Distributions.Hypergeometric

/-!
# Tests for the concentration of a score of a random order
-/

@[expose] public section

namespace MathlibExtTest.Probability.Concentration.RandomPermutation

open MathlibExt.Probability.RandomPermutation Finset Equiv
open scoped Nat

/-- **One place.** For $n = 1$ there is one order: the score equals its mean and the exponential
moment of the centred score is $1$. -/
theorem one_place (f : Perm (Fin 1) → ℝ) (σ : Perm (Fin 1)) (l : ℝ) :
    f σ = orderMean 1 f ∧ orderMean 1 (fun τ => Real.exp (l * (f τ - orderMean 1 f))) = 1 := by
  have h : σ = default := Subsingleton.elim _ _
  subst h
  simp [orderMean]

/-- The score `1` for the identity order of two examples and `0` for the other order. -/
noncomputable def idScore : Perm (Fin 2) → ℝ := fun σ => if σ = 1 then 1 else 0

-- The two orders of two examples.
private lemma univ_perm_two : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide

/-- **Two examples.** The score `idScore` changes by $c_0 = 1$ under the exchange; its mean is
$1/2$; the tail at $1/2$ holds one order of two, and the bound is $2 e^{-1/2}$. -/
theorem two_orders :
    (∀ σ (k l : Fin 2), k < l → |idScore (σ * swap k l) - idScore σ| ≤ 1) ∧
    orderMean 2 idScore = 1 / 2 ∧
    (#{σ | (1 / 2 : ℝ) ≤ idScore σ - orderMean 2 idScore} : ℝ) = 1 ∧
    (#{σ | (1 / 2 : ℝ) ≤ idScore σ - orderMean 2 idScore} : ℝ) ≤ 2 * Real.exp (-1 / 2) := by
  have hdiff : ∀ σ (k l : Fin 2), k < l → |idScore (σ * swap k l) - idScore σ| ≤ 1 := by
    intro σ k l _
    simp only [idScore]
    split_ifs <;> norm_num
  have hswap : (swap (0 : Fin 2) 1 : Perm (Fin 2)) ≠ 1 := by decide
  have hmean : orderMean 2 idScore = 1 / 2 := by
    rw [orderMean, univ_perm_two, sum_pair hswap.symm]
    simp [idScore, hswap]
  refine ⟨hdiff, hmean, ?_, ?_⟩
  · rw [hmean, univ_perm_two, filter_insert, filter_singleton]
    simp [idScore, hswap]
    norm_num
  · have h := (exchange_concentration (c := fun _ => 1) hdiff).2.1 (1 / 2) (by norm_num)
    convert h using 3 <;> norm_num

/-- **All places.** For $m = n = 3$ the sum over the first $m$ places is the total, so its
variance over the orders is $0$. -/
theorem all_places (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    orderMean 3 (fun σ => (∑ j ∈ univ.filter (fun j : Fin 3 => (j : ℕ) < 3), x (σ j) -
      (3 : ℕ) / (3 : ℕ) * ∑ i, x i) ^ 2) = 0 := by
  have h := (first_places (n := 3) (m := 3) le_rfl hx).2.2.1 (by norm_num)
  rw [h]
  norm_num

/-- **Four examples, half of them ones.** For $m = 2$: the sum over the first two places has the
mean $1$ and the variance $1/3$, at least $2/8$. -/
theorem half_ones_two :
    orderMean 4 (fun σ => ∑ j ∈ univ.filter (fun j : Fin (2 * 2) => (j : ℕ) < 2),
      if ((σ j : Fin (2 * 2)) : ℕ) < 2 then (1 : ℝ) else 0) = 1 ∧
    orderMean 4 (fun σ => (∑ j ∈ univ.filter (fun j : Fin (2 * 2) => (j : ℕ) < 2),
      (if ((σ j : Fin (2 * 2)) : ℕ) < 2 then (1 : ℝ) else 0) - 1) ^ 2) = 1 / 3 := by
  obtain ⟨-, -, h3, h4, -⟩ := half_ones (m := 2) (by norm_num)
  norm_num at h3 h4 ⊢
  exact ⟨h3, h4⟩


/-- **Two draws from four items, two of them marked.** The hypergeometric law of the number of
marked items drawn has the mean $1$ and the variance $1/3$: the mean and the variance of the sum
over the first two places in `half_ones_two`. -/
theorem hypergeometric_check :
    ∑ k ∈ range (2 + 1), (k : ℝ) * ProbabilityTheory.hypergeometricReal 4 2 2 k = 1 ∧
    ∑ k ∈ range (2 + 1), ((k : ℝ) - (2 : ℕ) * (2 : ℕ) / (4 : ℕ)) ^ 2 *
      ProbabilityTheory.hypergeometricReal 4 2 2 k = 1 / 3 := by
  refine ⟨(ProbabilityTheory.sum_mul_hypergeometricReal (N := 4) (K := 2) (n := 2) (by norm_num)
    (by norm_num) (by norm_num)).trans (by norm_num), ?_⟩
  exact (ProbabilityTheory.sum_sq_sub_mean_mul_hypergeometricReal (N := 4) (K := 2) (n := 2)
    (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- The population `(1, 1, 0, 0)`. -/
def halfPop : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- **The same variance under simple random sampling.** For the population $(1, 1, 0, 0)$ and
samples of size $2$, the sample mean has the mean $1/2$ and the variance $1/12$; the sum of the
sample, twice the sample mean, has the variance $4/12 = 1/3$, the variance of `half_ones_two`. -/
theorem simple_random_sampling_check :
    open MathlibExt.Probability.Causality in
    randExp 2 (sampleMean halfPop) = 1 / 2 ∧
    randExp 2 (fun S => (sampleMean halfPop S - popMean halfPop) ^ 2) = 1 / 12 := by
  open MathlibExt.Probability.Causality MathlibExt.Probability.Sampling in
  have h1 := randExp_sampleMean halfPop (n := 2) (by norm_num) (by simp)
  open MathlibExt.Probability.Causality MathlibExt.Probability.Sampling in
  have h2 := randExp_sq_sampleMean_sub_popMean halfPop (n := 2) (by norm_num) (by simp)
  have hmean : MathlibExt.Probability.Causality.popMean halfPop = 1 / 2 := by
    simp [MathlibExt.Probability.Causality.popMean, halfPop, Fin.sum_univ_four]; norm_num
  have hvar : MathlibExt.Probability.Causality.popVar halfPop = 1 / 3 := by
    rw [MathlibExt.Probability.Causality.popVar, hmean]
    simp [halfPop, Fin.sum_univ_four]; norm_num
  refine ⟨h1.trans hmean, h2.trans ?_⟩
  rw [hvar]; simp; norm_num

/-- **Sampling without replacement, as a count.** For a population on `Fin n` with values in
$[0, R]$, the count of `card_sample_tail_le` follows from `sampling_without_replacement`. -/
theorem card_sample_tail_le_of_first_places {n : ℕ} (c : Fin n → ℝ) {R t : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ c i ∧ c i ≤ R) (m : ℕ) (ht : 0 ≤ t) :
    (#{S ∈ powersetCard m (univ : Finset (Fin n)) |
        m * ((∑ i ∈ univ, c i) / #(univ : Finset (Fin n))) + t * m * R ≤ ∑ i ∈ S, c i} : ℝ) ≤
      Real.exp (-(2 * m * t ^ 2)) * ((#(univ : Finset (Fin n))).choose m : ℝ) := by
  rcases lt_or_ge n m with hnm | hmn
  · rw [powersetCard_eq_empty.2 (by simpa using hnm)]
    simp only [filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hx : ∀ i, c i ∈ Set.Icc 0 R := fun i => hc i (mem_univ i)
  have h := (sampling_without_replacement hmn hx (t := t * m * R) (by positivity)).2.1
  have hfil : (powersetCard m (univ : Finset (Fin n))).filter (fun S =>
      m * ((∑ i ∈ univ, c i) / #(univ : Finset (Fin n))) + t * m * R ≤ ∑ i ∈ S, c i) =
      (powersetCard m (univ : Finset (Fin n))).filter (fun S =>
        t * m * R ≤ ∑ i ∈ S, c i - m / n * ∑ i, c i) := by
    refine filter_congr fun S _ => ?_
    rw [card_univ, Fintype.card_fin]
    have e : (m : ℝ) * ((∑ i, c i) / n) = m / n * ∑ i, c i := by ring
    constructor <;> intro h <;> linarith
  rw [hfil]
  refine h.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, mul_comm]
  congr 1
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp
  · have : (m : ℝ) ≠ 0 := by positivity
    have : R ≠ 0 := hR.ne'
    congr 1
    field_simp
    ring


/-- **The count of `card_sample_tail_le` for the population $(1, 1, 0, 0)$.** For samples of size
$2$ and $t = 1/4$, at most $6 e^{-1/4}$ of the $6$ samples have a total at least $3/2$. -/
theorem card_sample_tail_le_check :
    (#{S ∈ powersetCard 2 (univ : Finset (Fin 4)) |
        2 * ((∑ i ∈ univ, halfPop i) / #(univ : Finset (Fin 4))) + 1 / 4 * 2 * 1 ≤
          ∑ i ∈ S, halfPop i} : ℝ) ≤ Real.exp (-(2 * 2 * (1 / 4) ^ 2)) * (Nat.choose 4 2 : ℝ) := by
  have h := Finset.card_sample_tail_le (univ : Finset (Fin 4)) halfPop (R := 1) (t := 1 / 4)
    one_pos (fun i _ => by fin_cases i <;> norm_num [halfPop]) univ_nonempty 2 (by norm_num)
  simpa using h

/-- **The orders that put two given examples first.** Of the $4! = 24$ orders of $4$ examples,
$2!\,2! = 4$ put the examples $0$ and $1$ at the first $2$ places. -/
theorem orders_of_a_set :
    #{σ : Perm (Fin 4) | (univ.filter (fun j : Fin 4 => (j : ℕ) < 2)).map σ.toEmbedding =
      {0, 1}} = 4 := by
  have h := (sampling_without_replacement (n := 4) (m := 2) (x := fun _ => (0 : ℝ)) (a := 0)
    (b := 0) (by norm_num) (fun _ => by simp) le_rfl).1 {0, 1} (by decide)
  rw [h]
  decide

/-- A function of one fair coin, as a function of the order of two examples. -/
noncomputable def coinScore (g : Bool → ℝ) : Perm (Fin 2) → ℝ := fun σ => g (decide (σ = 1))

/-- **Two examples and one coin.** For $|g(\mathrm{true}) - g(\mathrm{false})| \le c$, the order of
two examples is one fair choice: both the bound on the exponential moment of the centred score for
orders and McDiarmid's inequality for one fair coin give $e^{\lambda^2 c^2/8}$. -/
theorem two_orders_one_coin (g : Bool → ℝ) (c : NNReal) (hg : |g true - g false| ≤ c) (l : ℝ) :
    orderMean 2 (fun σ => Real.exp (l * (coinScore g σ - orderMean 2 (coinScore g)))) ≤
      Real.exp (l ^ 2 * (c : ℝ) ^ 2 / 8) ∧
    ProbabilityTheory.HasSubgaussianMGF
      (fun x : Fin 1 → Bool => g (x 0) - ∫ y : Fin 1 → Bool, g (y 0) ∂MeasureTheory.Measure.pi
        (fun _ => (ProbabilityTheory.uniformOn Set.univ : MeasureTheory.Measure Bool)))
      (∑ _i : Fin 1, c ^ 2 / 4)
      (MeasureTheory.Measure.pi
        (fun _ => (ProbabilityTheory.uniformOn Set.univ : MeasureTheory.Measure Bool))) := by
  have hg' : ∀ a b : Bool, |g a - g b| ≤ c := by
    intro a b
    cases a <;> cases b
    · simp
    · rw [abs_sub_comm]; exact hg
    · exact hg
    · simp
  constructor
  · have h := (exchange_concentration (n := 2) (f := coinScore g) (c := fun _ => c)
      (fun σ k l _ => hg' _ _)).1 l
    simpa using h
  · refine ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_bounded_differences
      (f := fun x : Fin 1 → Bool => g (x 0)) (c := fun _ => c) (measurable_of_countable _)
      fun x i y => ?_
    exact hg' _ _


-- The exchange of two places changes the number of inversions of an order of three examples by at
-- most `3` for the places `0 < l` and `1` for the places `1 < 2`.
private lemma inversions_diff : ∀ σ : Perm (Fin 3), ∀ k l : Fin 3, k < l →
    (MetaMathlibExt.permInversionCount (σ * swap k l) : ℤ) -
        MetaMathlibExt.permInversionCount σ ≤ (if (k : ℕ) = 0 then 3 else 1) ∧
      -(if (k : ℕ) = 0 then 3 else 1) ≤ (MetaMathlibExt.permInversionCount (σ * swap k l) : ℤ) -
        MetaMathlibExt.permInversionCount σ := by
  decide

/-- **The number of inversions of three examples.** An exchange of the places $0 < l$ changes it
by at most $3$, of the places $1 < 2$ by at most $1$, so $\sum_{k < 2} c_k^2 = 10$; its mean is
$3/2$, and the tail at $3/2$ holds the one order with $3$ inversions, at most $6 e^{-9/20}$. -/
theorem inversions_three :
    (∀ σ (k l : Fin 3), k < l →
      |(MetaMathlibExt.permInversionCount (σ * swap k l) : ℝ) -
        MetaMathlibExt.permInversionCount σ| ≤ (fun k : ℕ => if k = 0 then (3 : ℝ) else 1) k) ∧
    orderMean 3 (fun σ => (MetaMathlibExt.permInversionCount σ : ℝ)) = 3 / 2 ∧
    (#{σ : Perm (Fin 3) | (3 / 2 : ℝ) ≤ MetaMathlibExt.permInversionCount σ - 3 / 2} : ℝ) = 1 ∧
    (1 : ℝ) ≤ 6 * Real.exp (-9 / 20) := by
  have hdiff : ∀ σ (k l : Fin 3), k < l →
      |(MetaMathlibExt.permInversionCount (σ * swap k l) : ℝ) -
        MetaMathlibExt.permInversionCount σ| ≤ (fun k : ℕ => if k = 0 then (3 : ℝ) else 1) k := by
    intro σ k l hkl
    obtain ⟨h1, h2⟩ := inversions_diff σ k l hkl
    have r1 := (Int.cast_le (R := ℝ)).2 h1
    have r2 := (Int.cast_le (R := ℝ)).2 h2
    push_cast at r1 r2
    show _ ≤ if (k : ℕ) = 0 then (3 : ℝ) else 1
    rw [abs_le]
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, ↓reduceIte] at r1 r2 ⊢; exact ⟨by linarith, by linarith⟩
    · simp only [hk, ↓reduceIte] at r1 r2 ⊢; exact ⟨by linarith, by linarith⟩
  have hsum : 4 * ∑ σ : Perm (Fin 3), MetaMathlibExt.permInversionCount σ = 3 ! * (3 * (3 - 1)) :=
    MetaMathlibExt.four_mul_sum_permInversionCount
  have hmean : orderMean 3 (fun σ => (MetaMathlibExt.permInversionCount σ : ℝ)) = 3 / 2 := by
    have h9 : ∑ σ : Perm (Fin 3), MetaMathlibExt.permInversionCount σ = 9 := by
      norm_num [Nat.factorial] at hsum; omega
    rw [orderMean, ← Nat.cast_sum, h9]; norm_num [Nat.factorial]
  have hmax : ∀ σ : Perm (Fin 3), MetaMathlibExt.permInversionCount σ ≤ 3 := by decide
  have hcount : #{σ : Perm (Fin 3) | MetaMathlibExt.permInversionCount σ = 3} = 1 := by decide
  have hfilter : univ.filter (fun σ : Perm (Fin 3) =>
      (3 / 2 : ℝ) ≤ MetaMathlibExt.permInversionCount σ - 3 / 2) =
      univ.filter (fun σ : Perm (Fin 3) => MetaMathlibExt.permInversionCount σ = 3) := by
    refine filter_congr fun σ _ => ⟨fun h => ?_, fun h => ?_⟩
    · have : (3 : ℝ) ≤ MetaMathlibExt.permInversionCount σ := by linarith
      exact le_antisymm (hmax σ) (by exact_mod_cast this)
    · rw [h]; norm_num
  have hc : (#{σ : Perm (Fin 3) | (3 / 2 : ℝ) ≤ MetaMathlibExt.permInversionCount σ - 3 / 2} :
      ℝ) = 1 := by
    rw [hfilter, hcount]; norm_num
  refine ⟨hdiff, hmean, hc, ?_⟩
  have h := (exchange_concentration (f := fun σ => (MetaMathlibExt.permInversionCount σ : ℝ))
    (c := fun k : ℕ => if k = 0 then (3 : ℝ) else 1) hdiff).2.1 (3 / 2) (by norm_num)
  rw [hmean, hc] at h
  have hV : ∑ k ∈ range (3 - 1), (fun k : ℕ => if k = 0 then (3 : ℝ) else 1) k ^ 2 = 10 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [hV] at h
  convert h using 2
  · norm_num [Nat.factorial]
  · norm_num


/-- **One place drawn from three values.** For $m = 1$ the first example is drawn uniformly from
three examples with values $x_0, x_1, x_2 \in [a, b]$. For $t \ge 0$, dividing the upper-tail count
bound $3!\,e^{-2t^2/(b - a)^2}$ by $3!$ gives the same upper bound on the probability as Hoeffding's
inequality for one variable. -/
theorem one_place_of_three (x : Fin 3 → ℝ) {a b : ℝ} (hx : ∀ i, x i ∈ Set.Icc a b) {t : ℝ}
    (ht : 0 ≤ t) :
    (#{σ : Perm (Fin 3) | t ≤ ∑ j ∈ univ.filter (fun j : Fin 3 => (j : ℕ) < 1), x (σ j) -
      (1 : ℕ) / (3 : ℕ) * ∑ i, x i} : ℝ) ≤ 3 ! * Real.exp (-2 * t ^ 2 / ((1 : ℕ) * (b - a) ^ 2)) ∧
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).real
      {ω | t ≤ (1 / (1 : ℕ) : ℝ) * ∑ _i : Fin 1, x ω -
        (1 / (1 : ℕ) : ℝ) * ∑ _i : Fin 1,
          ∫ ω', x ω' ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))} ≤
      Real.exp (-2 * (1 : ℕ) * t ^ 2 / (b - a) ^ 2) := by
  refine ⟨(first_places (by norm_num) hx).2.2.2.1 t ht, ?_⟩
  exact MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le (n := 1)
    (Z := fun _ => x) (ProbabilityTheory.iIndepFun.of_subsingleton)
    (fun _ => (measurable_of_countable x).aemeasurable)
    (fun _ => MeasureTheory.ae_of_all _ hx) ht

/-- The weights `1, 1/2, 0, 0, …` of the places `0, 1, 2, 3, …`. -/
noncomputable def rate (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 1 / 2 else 0

/-- **A learning rate that decreases along the pass.** For three examples with values in
$[0, 1]$ and the weights $1, 1/2, 0$, each tail at $t \ge 0$ of the weighted sum holds at most
$6 e^{-8 t^2/5}$ of the orders, since $\sum_{k < 2} (w_k - w_2)^2 = 5/4$. -/
theorem decreasing_rate (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    (#{σ : Perm (Fin 3) | t ≤ ∑ j : Fin 3, rate j * x (σ j) -
      (∑ j : Fin 3, rate j) * (∑ i, x i) / 3} : ℝ) ≤ 6 * Real.exp (-(8 * t ^ 2 / 5)) := by
  have hw : ∀ k l, k ≤ l → l < 3 → rate l ≤ rate k := by
    intro k l hkl hl
    interval_cases l <;> interval_cases k <;> norm_num [rate]
  have h := (decreasing_weights hw hx).2.2.1 t ht
  have hs : ∑ k ∈ range (3 - 1), (rate k - rate (3 - 1)) ^ 2 = 5 / 4 := by
    simp [Finset.sum_range_succ, rate]; norm_num
  rw [hs] at h
  convert h using 3
  · norm_num [Nat.factorial]
  · ring

/-- **One constant for the inversions.** Every exchange changes the number of inversions of three
examples by at most $3$, so each tail at $t \ge 0$ holds at most $6 e^{-t^2/9}$ of the orders,
and for $\delta = 1/2$ at most $3$ orders are $3\sqrt{\log 4}$ or more from the mean. -/
theorem inversions_one_constant {t : ℝ} (ht : 0 ≤ t) :
    (#{σ : Perm (Fin 3) | t ≤ (MetaMathlibExt.permInversionCount σ : ℝ) -
      orderMean 3 (fun σ => (MetaMathlibExt.permInversionCount σ : ℝ))} : ℝ) ≤
      6 * Real.exp (-(t ^ 2 / 9)) ∧
    (#{σ : Perm (Fin 3) | 3 * √((3 - 1 : ℕ) * Real.log (2 / (1 / 2)) / 2) ≤
      |(MetaMathlibExt.permInversionCount σ : ℝ) -
        orderMean 3 (fun σ => (MetaMathlibExt.permInversionCount σ : ℝ))|} : ℝ) ≤ 3 := by
  have hdiff : ∀ σ (k l : Fin 3), k < l →
      |(MetaMathlibExt.permInversionCount (σ * swap k l) : ℝ) -
        MetaMathlibExt.permInversionCount σ| ≤ 3 := by
    intro σ k l hkl
    refine ((inversions_three).1 σ k l hkl).trans ?_
    simp only; split_ifs <;> norm_num
  obtain ⟨h1, -, h3⟩ := one_constant (f := fun σ => (MetaMathlibExt.permInversionCount σ : ℝ))
    hdiff
  refine ⟨?_, ?_⟩
  · have := h1 t ht
    convert this using 3
    · norm_num [Nat.factorial]
    · norm_num; ring
  · have := h3 (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    convert this using 1
    norm_num [Nat.factorial]

end MathlibExtTest.Probability.Concentration.RandomPermutation
