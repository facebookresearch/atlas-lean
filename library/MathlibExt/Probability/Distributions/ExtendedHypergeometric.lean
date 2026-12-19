/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import MathlibExt.Probability.Distributions.Hypergeometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The extended hypergeometric distribution

For natural numbers $N$, $m_A$, $m_B$ with $m_A, m_B \le N$, the extended (Fisher noncentral)
hypergeometric distribution with parameter $\alpha$ gives each natural number $k$ of
$\{L, \dots, U\}$, where $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, a probability
proportional to $\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{k\alpha}$ (`extHypergeom`). It is an
exponential tilt of the hypergeometric distribution, of
`MathlibExt.Probability.Distributions.Hypergeometric`, by $e^{k\alpha}$, which makes its
distribution function strictly decreasing in $\alpha$ and its likelihood ratios monotone in $x$;
the median interval and the test-inverted confidence intervals of Mainali and Slud rest on these.

## Main results

- `extHypergeom_nonneg` and `sum_extHypergeom`: the values are nonnegative and, for
  $m_A, m_B \le N$, sum to $1$ over $\{L, \dots, U\}$.
- `extHypergeom_zero`: for $\alpha = 0$ it is the hypergeometric distribution.
- `extHypergeom_comm`: exchanging $m_A$ and $m_B$ changes no value.
- `extHypergeom_cdf_strictAnti_tendsto`: the distribution function $F(x, \alpha)$ decreases
  strictly in $\alpha$, from $1$ to $0$, for $L \le x < U$.
- `extHypergeom_median_set_eq_Icc`: for $L < x < U$, the $\alpha$ for which $x$ is a median form
  the closed interval $[F(x-1,\cdot)^{-1}(1/2), F(x,\cdot)^{-1}(1/2)]$, whose interior is the
  median interval.
- `extHypergeom_likelihood_extremes`: the likelihood at $X = L$ decreases strictly in $\alpha$ and
  tends to $1$ as $\alpha \to -\infty$, and at $X = U$ it increases strictly and tends to $1$ as
  $\alpha \to \infty$.
- `extHypergeom_testInverted_interval`: the monotone likelihood ratio, the two tails of the
  equal-tailed test, and the test-inverted confidence set, an interval whose coverage probability
  is at least $1 - \gamma$.

## Notes

Not stated here: the approximate normality of the maximum likelihood estimator for large counts,
the capped values $\mp\log(2N^2)$ that the source's software reports at the extreme counts, and
the existence of a maximiser of the likelihood for $L < X < U$.

## References

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of
  affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
  ONE 20(1) (2025), e0316650, https://doi.org/10.1371/journal.pone.0316650, section "Models,
  parameters and intervals": "The parameter" ((2)), "The maximum likelihood estimator",
  "Special handling of the most extreme co-occurrences", "Advances: The median interval" ((3)) and
  "Advances: Four types of confidence intervals" ((4)).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Real Filter Topology

/-- **The extended hypergeometric distribution.** For natural numbers $N$, $m_A$, $m_B$, a real
$\alpha$ and a natural number $k$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, the
value at $k$ is

$$\frac{\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{k\alpha}}
{\sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{j\alpha}}$$

for $L \le k \le U$, and $0$ for every other $k$. The subtractions are those of the natural numbers,
which cut off at $0$. For $m_A, m_B \le N$ every term of the sum is positive, and these values are
the probabilities of the extended hypergeometric distribution on $\{L, \dots, U\}$; otherwise no $k$
satisfies $L \le k \le U$, and every value is $0$.

Source: introduced here, for the distribution (2) of K. P. Mainali and E. Slud,
"CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data
that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section
"The parameter", which is defined there for the number of sites that two species both occupy, out of
$N$ sites, the first species occupying $m_A$ of them and the second $m_B$. -/
noncomputable def extHypergeom (N mA mB : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  if k ∈ Icc (mA + mB - N) (min mA mB) then
    (mA.choose k * (N - mA).choose (mB - k) : ℝ) * exp (k * α) /
      ∑ j ∈ Icc (mA + mB - N) (min mA mB),
        (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α)
  else 0

section Basic

variable {N mA mB : ℕ}

-- The weight of `k` in the support.
private theorem weight_pos (hA : mA ≤ N) {k : ℕ}
    (hk : k ∈ Icc (mA + mB - N) (min mA mB)) :
    (0 : ℝ) < mA.choose k * (N - mA).choose (mB - k) := by
  rw [mem_Icc] at hk
  have h1 : k ≤ mA := le_trans hk.2 (min_le_left _ _)
  have h2 : mB - k ≤ N - mA := by omega
  have := Nat.choose_pos h1
  have := Nat.choose_pos h2
  positivity

private theorem support_nonempty (hA : mA ≤ N) (hB : mB ≤ N) :
    (Icc (mA + mB - N) (min mA mB)).Nonempty :=
  ⟨min mA mB, mem_Icc.2 ⟨by omega, le_rfl⟩⟩

private theorem denom_pos (hA : mA ≤ N) (hB : mB ≤ N) (α : ℝ) :
    0 < ∑ j ∈ Icc (mA + mB - N) (min mA mB),
      (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) :=
  sum_pos (fun _ hj => mul_pos (weight_pos hA hj) (exp_pos _)) (support_nonempty hA hB)

/-- **Extended hypergeometric probabilities are nonnegative.** For natural numbers $N$, $m_A$,
$m_B$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a
natural number $k$, let $P_a(X = k)$ be
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
for $L \le k \le U$, and $0$ for every other $k$, the subtractions being those of the natural
numbers. Then $P_a(X = k) \ge 0$.

Source: derived here. -/
theorem extHypergeom_nonneg (N mA mB : ℕ) (α : ℝ) (k : ℕ) :
    0 ≤ extHypergeom N mA mB α k := by
  unfold extHypergeom
  split_ifs
  · apply div_nonneg (by positivity)
    exact sum_nonneg fun _ _ => by positivity
  · exact le_rfl

/-- **Extended hypergeometric probabilities sum to one.** Let $N$, $m_A$, $m_B$ be natural numbers
with $m_A, m_B \le N$, let $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$
and a natural number $k$ with $L \le k \le U$ let $P_a(X = k)$ be
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$.
Then $\sum_{k=L}^{U} P_a(X = k) = 1$.

Source: derived here. -/
theorem sum_extHypergeom (hA : mA ≤ N) (hB : mB ≤ N) (α : ℝ) :
    ∑ k ∈ Icc (mA + mB - N) (min mA mB), extHypergeom N mA mB α k = 1 := by
  have hpos := denom_pos hA hB α
  rw [Finset.sum_congr rfl fun k hk => by rw [extHypergeom, ite_eq_left hk], ← Finset.sum_div,
    div_self hpos.ne']

-- Vandermonde's identity over the support.
private theorem sum_weight_support (hA : mA ≤ N) (hB : mB ≤ N) :
    ∑ j ∈ Icc (mA + mB - N) (min mA mB), (mA.choose j * (N - mA).choose (mB - j) : ℝ) =
      N.choose mB := by
  have h1 := ProbabilityTheory.sum_hypergeometricReal hA hB
  have hpos : (0 : ℝ) < N.choose mB := by exact_mod_cast Nat.choose_pos hB
  have h2 : ∑ j ∈ range (mB + 1), (mA.choose j * (N - mA).choose (mB - j) : ℝ) =
      N.choose mB := by
    rw [← div_eq_one_iff_eq hpos.ne', Finset.sum_div, ← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ProbabilityTheory.hypergeometricReal_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [← h2]
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · rw [mem_Icc] at hj
    exact mem_range.2 (by omega)
  · rw [mem_range] at hj
    rw [mem_Icc, not_and_or] at hj'
    rcases hj' with h | h
    · have : N - mA < mB - j := by omega
      simp [Nat.choose_eq_zero_of_lt this]
    · have : mA < j := by omega
      simp [Nat.choose_eq_zero_of_lt this]

/-- **Zero affinity gives the hypergeometric distribution.** Let $m_A, m_B \le N$, with
$L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a natural number $k$
let $P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$, and $0$ for other $k$. For every natural number $k$, $P_0(X = k)$ is the
hypergeometric probability $\binom{m_A}{k}\binom{N-m_A}{m_B-k}/\binom{N}{m_B}$ when $k \le m_B$, and
$0$ when $k > m_B$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "The parameter" and Fig 2, which states that for zero affinity
the distribution of the number of sites that both species occupy is the hypergeometric null
distribution; the proof is derived here. -/
theorem extHypergeom_zero (hA : mA ≤ N) (hB : mB ≤ N) (k : ℕ) :
    extHypergeom N mA mB 0 k = ProbabilityTheory.hypergeometricReal N mA mB k := by
  unfold extHypergeom
  simp only [mul_zero, exp_zero, mul_one]
  rw [sum_weight_support hA hB]
  split_ifs with hk
  · rw [ProbabilityTheory.hypergeometricReal_of_le (by rw [mem_Icc] at hk; omega)]
  · rw [mem_Icc, not_and_or] at hk
    rcases hk with h | h
    · by_cases hkB : k ≤ mB
      · rw [ProbabilityTheory.hypergeometricReal_of_le hkB]
        have : N - mA < mB - k := by omega
        simp [Nat.choose_eq_zero_of_lt this]
      · rw [ProbabilityTheory.hypergeometricReal_of_lt (by omega)]
    · by_cases hkB : k ≤ mB
      · have : mA < k := by omega
        rw [ProbabilityTheory.hypergeometricReal_of_lt' this]
      · rw [ProbabilityTheory.hypergeometricReal_of_lt (by omega)]

-- `C(M, a) C(M - a, b) = C(M, b) C(M - b, a)`.
private theorem choose_mul_choose_comm (M a b : ℕ) :
    M.choose a * (M - a).choose b = M.choose b * (M - b).choose a := by
  have h1 := Nat.choose_mul (n := M) (k := a + b) (s := a) (by omega)
  have h2 := Nat.choose_mul (n := M) (k := a + b) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h1, ← h2, Nat.choose_symm_add]

-- The symmetry of the weights, up to a factor that does not depend on `k`.
private theorem weight_comm (hA : mA ≤ N) (hB : mB ≤ N) {k : ℕ}
    (hk : k ∈ Icc (mA + mB - N) (min mA mB)) :
    mA.choose k * (N - mA).choose (mB - k) * N.choose mA =
      mB.choose k * (N - mB).choose (mA - k) * N.choose mB := by
  rw [mem_Icc] at hk
  have hkA : k ≤ mA := le_trans hk.2 (min_le_left _ _)
  have hkB : k ≤ mB := le_trans hk.2 (min_le_right _ _)
  have e1 := Nat.choose_mul (n := N) (k := mA) (s := k) hkA
  have e2 := Nat.choose_mul (n := N) (k := mB) (s := k) hkB
  have e3 := choose_mul_choose_comm (N - k) (mA - k) (mB - k)
  have e4 : N - k - (mA - k) = N - mA := by omega
  have e5 : N - k - (mB - k) = N - mB := by omega
  rw [e4, e5] at e3
  calc mA.choose k * (N - mA).choose (mB - k) * N.choose mA
      = (N.choose mA * mA.choose k) * (N - mA).choose (mB - k) := by ring
    _ = N.choose k * ((N - k).choose (mA - k) * (N - mA).choose (mB - k)) := by rw [e1]; ring
    _ = N.choose k * ((N - k).choose (mB - k) * (N - mB).choose (mA - k)) := by rw [e3]
    _ = (N.choose mB * mB.choose k) * (N - mB).choose (mA - k) := by rw [e2]; ring
    _ = mB.choose k * (N - mB).choose (mA - k) * N.choose mB := by ring

/-- **The extended hypergeometric distribution is symmetric in the two margins.** For natural
numbers $N$, $m_A$, $m_B$, a real $a$ and a natural number $k$, with $L = \max(m_A + m_B - N, 0)$
and $U = \min(m_A, m_B)$, let $P^{m_A, m_B}_a(k)$ be

$$\frac{\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka}}
{\sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}}$$

for $L \le k \le U$, and $0$ for every other $k$, the subtractions being those of the natural
numbers. Then $P^{m_A, m_B}_a(k) = P^{m_B, m_A}_a(k)$: exchanging $m_A$ and $m_B$ changes no value.

Source: derived here. -/
theorem extHypergeom_comm (N mA mB : ℕ) (α : ℝ) (k : ℕ) :
    extHypergeom N mA mB α k = extHypergeom N mB mA α k := by
  by_cases hAB : mA ≤ N ∧ mB ≤ N
  · obtain ⟨hA, hB⟩ := hAB
    have hS : Icc (mA + mB - N) (min mA mB) = Icc (mB + mA - N) (min mB mA) := by
      rw [add_comm, min_comm]
    have hcA : (0 : ℝ) < N.choose mA := by exact_mod_cast Nat.choose_pos hA
    have hcB : (0 : ℝ) < N.choose mB := by exact_mod_cast Nat.choose_pos hB
    have hw : ∀ j ∈ Icc (mA + mB - N) (min mA mB),
        (mA.choose j * (N - mA).choose (mB - j) : ℝ) =
          (mB.choose j * (N - mB).choose (mA - j) : ℝ) * (N.choose mB / N.choose mA) := by
      intro j hj
      have := weight_comm hA hB hj
      have h' : (mA.choose j * (N - mA).choose (mB - j) : ℝ) * N.choose mA =
          (mB.choose j * (N - mB).choose (mA - j) : ℝ) * N.choose mB := by exact_mod_cast this
      field_simp
      linarith
    set c : ℝ := N.choose mB / N.choose mA with hc_def
    have hc : 0 < c := div_pos hcB hcA
    unfold extHypergeom
    rw [← hS]
    split_ifs with hk
    · have hnum : (mA.choose k * (N - mA).choose (mB - k) : ℝ) * exp (k * α) =
          c * ((mB.choose k * (N - mB).choose (mA - k) : ℝ) * exp (k * α)) := by
        rw [hw k hk]; ring
      have hden : ∑ j ∈ Icc (mA + mB - N) (min mA mB),
          (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) =
            c * ∑ j ∈ Icc (mA + mB - N) (min mA mB),
              (mB.choose j * (N - mB).choose (mA - j) : ℝ) * exp (j * α) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [hw j hj]; ring
      rw [hnum, hden, mul_div_mul_left _ _ hc.ne']
    · rfl
  · have hk : k ∉ Icc (mA + mB - N) (min mA mB) := by
      rw [mem_Icc]; omega
    have hk' : k ∉ Icc (mB + mA - N) (min mB mA) := by
      rw [mem_Icc]; omega
    simp [extHypergeom, hk, hk']

end Basic

/-! ### The distribution function -/

section CDF

variable {N mA mB : ℕ}

-- The tilted weight of `j`.
private noncomputable def tw (N mA mB : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α)

private theorem tw_pos (hA : mA ≤ N) (α : ℝ) {j : ℕ} (hj : j ∈ Icc (mA + mB - N) (min mA mB)) :
    0 < tw N mA mB α j :=
  mul_pos (weight_pos hA hj) (exp_pos _)

private theorem tw_nonneg (α : ℝ) (j : ℕ) : 0 ≤ tw N mA mB α j := by
  unfold tw; positivity

-- The distribution function as a ratio of tilted weights.
private theorem cdf_eq (x : ℕ) (α : ℝ) :
    ∑ k ∈ range (x + 1), extHypergeom N mA mB α k =
      (∑ j ∈ (Icc (mA + mB - N) (min mA mB)).filter (· ≤ x), tw N mA mB α j) /
        ∑ j ∈ Icc (mA + mB - N) (min mA mB), tw N mA mB α j := by
  rw [Finset.sum_div]
  have h1 : ∑ k ∈ range (x + 1), extHypergeom N mA mB α k =
      ∑ k ∈ (range (x + 1)).filter (· ∈ Icc (mA + mB - N) (min mA mB)),
        extHypergeom N mA mB α k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold extHypergeom
    split_ifs <;> rfl
  rw [h1]
  have h2 : (range (x + 1)).filter (· ∈ Icc (mA + mB - N) (min mA mB)) =
      (Icc (mA + mB - N) (min mA mB)).filter (· ≤ x) := by
    ext k; simp [and_comm]
  rw [h2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_filter] at hk
  rw [extHypergeom, ite_eq_left hk.1]
  rfl

-- The tilted weights split at `x`.
private theorem sum_tw_split (x : ℕ) (α : ℝ) :
    ∑ j ∈ Icc (mA + mB - N) (min mA mB), tw N mA mB α j =
      ∑ j ∈ (Icc (mA + mB - N) (min mA mB)).filter (· ≤ x), tw N mA mB α j +
        ∑ j ∈ (Icc (mA + mB - N) (min mA mB)).filter (fun j => ¬ j ≤ x), tw N mA mB α j :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

private theorem cdf_strictAnti (hA : mA ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x)
    (hxU : x < min mA mB) :
    StrictAnti fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k := by
  intro α β hαβ
  simp only
  set S := Icc (mA + mB - N) (min mA mB)
  set P := fun γ => ∑ j ∈ S.filter (· ≤ x), tw N mA mB γ j
  set Q := fun γ => ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB γ j
  have hLS : mA + mB - N ∈ S.filter (· ≤ x) := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, hLx⟩
  have hUS : min mA mB ∈ S.filter (fun j => ¬ j ≤ x) :=
    mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, by omega⟩
  have hPpos : ∀ γ, 0 < P γ := fun γ => Finset.sum_pos' (fun j _ => tw_nonneg γ j)
    ⟨_, hLS, tw_pos hA γ (mem_filter.1 hLS).1⟩
  have hQpos : ∀ γ, 0 < Q γ := fun γ => Finset.sum_pos' (fun j _ => tw_nonneg γ j)
    ⟨_, hUS, tw_pos hA γ (mem_filter.1 hUS).1⟩
  rw [cdf_eq, cdf_eq, sum_tw_split x α, sum_tw_split x β]
  change P β / (P β + Q β) < P α / (P α + Q α)
  rw [div_lt_div_iff₀ (by linarith [hPpos β, hQpos β]) (by linarith [hPpos α, hQpos α])]
  -- `P β Q α < P α Q β`
  have key : P β * Q α < P α * Q β := by
    simp only [P, Q, Finset.sum_mul_sum]
    rw [← sub_pos, ← Finset.sum_sub_distrib]
    refine Finset.sum_pos' (fun j hj => ?_) ⟨_, hLS, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun k hk => ?_
      rw [mem_filter] at hj hk
      have hjk : (j : ℝ) < k := by exact_mod_cast (show j < k by omega)
      unfold tw
      have h1 : exp (j * α) * exp (k * β) ≥ exp (j * β) * exp (k * α) := by
        rw [← exp_add, ← exp_add]
        exact exp_le_exp.2 (by nlinarith)
      have hw : 0 ≤ (mA.choose j * (N - mA).choose (mB - j) : ℝ) *
          (mA.choose k * (N - mA).choose (mB - k) : ℝ) := by positivity
      nlinarith [hw, h1]
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun k hk => ?_) ⟨_, hUS, ?_⟩
      · rw [mem_filter] at hk
        have hjk : ((mA + mB - N : ℕ) : ℝ) < k := by exact_mod_cast (show mA + mB - N < k by omega)
        unfold tw
        have h1 : exp ((mA + mB - N : ℕ) * α) * exp (k * β) ≥
            exp ((mA + mB - N : ℕ) * β) * exp (k * α) := by
          rw [← exp_add, ← exp_add]
          exact exp_le_exp.2 (by nlinarith)
        have hw : 0 ≤ (mA.choose (mA + mB - N) * (N - mA).choose (mB - (mA + mB - N)) : ℝ) *
            (mA.choose k * (N - mA).choose (mB - k) : ℝ) := by positivity
        nlinarith [hw, h1]
      · have hjk : ((mA + mB - N : ℕ) : ℝ) < (min mA mB : ℕ) := by
          exact_mod_cast (show mA + mB - N < min mA mB by omega)
        unfold tw
        have h1 : exp ((mA + mB - N : ℕ) * α) * exp ((min mA mB : ℕ) * β) >
            exp ((mA + mB - N : ℕ) * β) * exp ((min mA mB : ℕ) * α) := by
          rw [← exp_add, ← exp_add]
          exact exp_lt_exp.2 (by nlinarith)
        have hw : 0 < (mA.choose (mA + mB - N) * (N - mA).choose (mB - (mA + mB - N)) : ℝ) *
            (mA.choose (min mA mB) * (N - mA).choose (mB - min mA mB) : ℝ) :=
          mul_pos (weight_pos hA (mem_filter.1 hLS).1) (weight_pos hA (mem_filter.1 hUS).1)
        nlinarith [hw, h1]
  nlinarith [key]

-- The ratio of two tilted weights.
private theorem tw_div (hA : mA ≤ N) (α : ℝ) {j k : ℕ} (hk : k ∈ Icc (mA + mB - N) (min mA mB)) :
    tw N mA mB α j / tw N mA mB α k =
      (mA.choose j * (N - mA).choose (mB - j) : ℝ) / (mA.choose k * (N - mA).choose (mB - k)) *
        exp (((j : ℝ) - k) * α) := by
  have := weight_pos hA hk
  unfold tw
  rw [sub_mul, exp_sub]
  field_simp

private theorem cdf_continuous (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) :
    Continuous fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k := by
  simp only [cdf_eq]
  refine Continuous.div ?_ ?_ fun α => (denom_pos hA hB α).ne'
  · exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  · exact continuous_finsetSum _ fun j _ => continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem cdf_tendsto_atBot (hA : mA ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x) (hB : mB ≤ N) :
    Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atBot (𝓝 1) := by
  set S := Icc (mA + mB - N) (min mA mB)
  set L := mA + mB - N
  have hLS : L ∈ S := mem_Icc.2 ⟨le_rfl, by omega⟩
  have hLP : L ∈ S.filter (· ≤ x) := mem_filter.2 ⟨hLS, hLx⟩
  -- `1 - F = Q / S ≤ Q / tw L`
  have hbound : ∀ α, 0 ≤ 1 - ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
      1 - ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ≤
        ∑ k ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α k / tw N mA mB α L := by
    intro α
    have hden : 0 < ∑ j ∈ S, tw N mA mB α j := denom_pos hA hB α
    have hP : tw N mA mB α L ≤ ∑ j ∈ S.filter (· ≤ x), tw N mA mB α j :=
      Finset.single_le_sum (fun j _ => tw_nonneg α j) hLP
    have hQ : 0 ≤ ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α j :=
      Finset.sum_nonneg fun j _ => tw_nonneg α j
    have hL := tw_pos hA α hLS
    rw [cdf_eq]
    change 0 ≤ 1 - (∑ j ∈ S.filter (· ≤ x), tw N mA mB α j) / ∑ j ∈ S, tw N mA mB α j ∧ _
    have hsplit := sum_tw_split (N := N) (mA := mA) (mB := mB) x α
    change ∑ j ∈ S, tw N mA mB α j = _ at hsplit
    constructor
    · rw [sub_nonneg, div_le_one hden]
      linarith
    · rw [← Finset.sum_div]
      have h1 : 1 - (∑ j ∈ S.filter (· ≤ x), tw N mA mB α j) / ∑ j ∈ S, tw N mA mB α j =
          (∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α j) / ∑ j ∈ S, tw N mA mB α j := by
        have hS0 : ∑ j ∈ S, tw N mA mB α j ≠ 0 := hden.ne'
        field_simp
        linarith
      rw [h1]
      apply div_le_div_of_nonneg_left hQ hL
      linarith
  have hlim : Tendsto (fun α => ∑ k ∈ S.filter (fun j => ¬ j ≤ x),
      tw N mA mB α k / tw N mA mB α L) atBot (𝓝 0) := by
    have : ∀ k ∈ S.filter (fun j => ¬ j ≤ x), Tendsto (fun α => tw N mA mB α k / tw N mA mB α L)
        atBot (𝓝 0) := by
      intro k hk
      rw [mem_filter] at hk
      have hkL : (0 : ℝ) < (k : ℝ) - L := by
        have : L < k := by omega
        have : (L : ℝ) < k := by exact_mod_cast this
        linarith
      simp only [tw_div hA _ hLS]
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hkL)).const_mul
        ((mA.choose k * (N - mA).choose (mB - k) : ℝ) / (mA.choose L * (N - mA).choose (mB - L)))
      simpa using this
    simpa using tendsto_finsetSum _ this
  have hlim' : Tendsto (fun α => 1 - ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atBot
      (𝓝 0) :=
    squeeze_zero (fun α => (hbound α).1) (fun α => (hbound α).2) hlim
  have := hlim'.const_sub 1
  simpa using this

private theorem cdf_tendsto_atTop (hA : mA ≤ N) (hB : mB ≤ N) {x : ℕ} (hxU : x < min mA mB) :
    Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atTop (𝓝 0) := by
  set S := Icc (mA + mB - N) (min mA mB)
  set U := min mA mB
  have hUS : U ∈ S := mem_Icc.2 ⟨by omega, le_rfl⟩
  have hUQ : U ∈ S.filter (fun j => ¬ j ≤ x) := mem_filter.2 ⟨hUS, by omega⟩
  have hbound : ∀ α, 0 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
      ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ≤
        ∑ k ∈ S.filter (· ≤ x), tw N mA mB α k / tw N mA mB α U := by
    intro α
    refine ⟨Finset.sum_nonneg fun k _ => extHypergeom_nonneg _ _ _ _ _, ?_⟩
    have hden := denom_pos hA hB α
    have hQ : tw N mA mB α U ≤ ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB α j :=
      Finset.single_le_sum (fun j _ => tw_nonneg α j) hUQ
    have hP : 0 ≤ ∑ j ∈ S.filter (· ≤ x), tw N mA mB α j :=
      Finset.sum_nonneg fun j _ => tw_nonneg α j
    have hU := tw_pos hA α hUS
    have hsplit := sum_tw_split (N := N) (mA := mA) (mB := mB) x α
    change ∑ j ∈ S, tw N mA mB α j = _ at hsplit
    rw [cdf_eq, ← Finset.sum_div]
    apply div_le_div_of_nonneg_left hP hU
    linarith
  have hlim : Tendsto (fun α => ∑ k ∈ S.filter (· ≤ x), tw N mA mB α k / tw N mA mB α U)
      atTop (𝓝 0) := by
    have : ∀ k ∈ S.filter (· ≤ x), Tendsto (fun α => tw N mA mB α k / tw N mA mB α U)
        atTop (𝓝 0) := by
      intro k hk
      rw [mem_filter] at hk
      have hkU : (k : ℝ) - U < 0 := by
        have : k < U := by omega
        have : (k : ℝ) < U := by exact_mod_cast this
        linarith
      simp only [tw_div hA _ hUS]
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hkU)).const_mul
        ((mA.choose k * (N - mA).choose (mB - k) : ℝ) / (mA.choose U * (N - mA).choose (mB - U)))
      simpa using this
    simpa using tendsto_finsetSum _ this
  exact squeeze_zero (fun α => (hbound α).1) (fun α => (hbound α).2) hlim

-- The distribution function is antitone in `α` for every `x`.
private theorem cdf_antitone (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) :
    Antitone fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k := by
  intro α β hαβ
  simp only
  set S := Icc (mA + mB - N) (min mA mB)
  set P := fun γ => ∑ j ∈ S.filter (· ≤ x), tw N mA mB γ j
  set Q := fun γ => ∑ j ∈ S.filter (fun j => ¬ j ≤ x), tw N mA mB γ j
  have hS : ∀ γ, 0 < P γ + Q γ := fun γ => by
    have h := denom_pos hA hB γ
    have hsplit := sum_tw_split (N := N) (mA := mA) (mB := mB) x γ
    change ∑ j ∈ S, tw N mA mB γ j = P γ + Q γ at hsplit
    rw [← hsplit]; exact h
  have hP : ∀ γ, 0 ≤ P γ := fun γ => Finset.sum_nonneg fun j _ => tw_nonneg γ j
  have hQ : ∀ γ, 0 ≤ Q γ := fun γ => Finset.sum_nonneg fun j _ => tw_nonneg γ j
  rw [cdf_eq, cdf_eq, sum_tw_split x α, sum_tw_split x β]
  change P β / (P β + Q β) ≤ P α / (P α + Q α)
  rw [div_le_div_iff₀ (hS β) (hS α)]
  have key : P β * Q α ≤ P α * Q β := by
    simp only [P, Q, Finset.sum_mul_sum]
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j hj => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [mem_filter] at hj hk
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    unfold tw
    have h1 : exp (j * α) * exp (k * β) ≥ exp (j * β) * exp (k * α) := by
      rw [← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith)
    have hw : 0 ≤ (mA.choose j * (N - mA).choose (mB - j) : ℝ) *
        (mA.choose k * (N - mA).choose (mB - k) : ℝ) := by positivity
    nlinarith [hw, h1]
  nlinarith [key, hP α, hP β, hQ α, hQ β]

-- The probabilities off the support vanish, and the support carries mass one.
private theorem extHypergeom_eq_zero {α : ℝ} {k : ℕ} (hk : k ∉ Icc (mA + mB - N) (min mA mB)) :
    extHypergeom N mA mB α k = 0 := by
  simp [extHypergeom, hk]

private theorem sum_range_add_sum_Icc (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) (α : ℝ) :
    ∑ k ∈ range x, extHypergeom N mA mB α k +
      ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k = 1 := by
  have hdisj : Disjoint (range x) (Icc x (min mA mB)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [mem_range] at hk
    rw [mem_Icc] at hk'
    omega
  rw [← Finset.sum_union hdisj, ← sum_extHypergeom hA hB α]
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => extHypergeom_eq_zero hk)
  rw [mem_Icc] at hk
  rw [mem_union, mem_range, mem_Icc]
  omega

-- `P(X ≥ x)` is monotone in `α`.
private theorem upper_monotone (hA : mA ≤ N) (hB : mB ≤ N) (x : ℕ) :
    Monotone fun α => ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k := by
  intro α β hαβ
  simp only
  have h1 := sum_range_add_sum_Icc hA hB x α
  have h2 := sum_range_add_sum_Icc hA hB x β
  rcases x with _ | y
  · simp only [range_zero, sum_empty, zero_add] at h1 h2
    rw [h1, h2]
  · have := cdf_antitone hA hB y hαβ
    simp only at this
    linarith

-- The value `p ∈ (0, 1)` is taken once.
private theorem existsUnique_cdf_eq (hA : mA ≤ N) (hB : mB ≤ N) {x : ℕ} (hLx : mA + mB - N ≤ x)
    (hxU : x < min mA mB) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! a, ∑ k ∈ range (x + 1), extHypergeom N mA mB a k = p := by
  have hanti := cdf_strictAnti hA hLx hxU
  have h1 := (cdf_tendsto_atBot hA hLx hB).eventually (lt_mem_nhds hp1)
  have h2 := (cdf_tendsto_atTop hA hB hxU).eventually (gt_mem_nhds hp0)
  obtain ⟨a₁, ha₁⟩ := h1.exists
  obtain ⟨a₂, ha₂⟩ := h2.exists
  have hle : a₁ ≤ a₂ := by
    by_contra h
    have := hanti (lt_of_not_ge h)
    simp only at this ha₁ ha₂
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc' hle (cdf_continuous hA hB x).continuousOn
    ⟨ha₂.le, ha₁.le⟩
  exact ⟨a, ha, fun a' ha' => hanti.injective (ha'.trans ha.symm)⟩

end CDF

/-! ### The distribution function, the median interval and the extreme counts -/

section Results

variable {N mA mB : ℕ}

/-- **The distribution function decreases strictly in the affinity.** Let $N$, $m_A$, $m_B$ be
natural numbers, $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a
natural number $x$ let $F(x, a) = \sum_{k \le x} P_a(X = k)$, where $P_a(X = k)$ is the extended
hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$. For every natural number $x$ with $L \le x < U$,
which forces $m_A, m_B \le N$, the function $a \mapsto F(x, a)$ is strictly decreasing, tends to $1$
as $a \to -\infty$ and tends to $0$ as $a \to \infty$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Advances: The median interval", which states this for
$L < x < U$; the proof is derived here. -/
theorem extHypergeom_cdf_strictAnti_tendsto {x : ℕ} (hLx : mA + mB - N ≤ x) (hxU : x < min mA mB) :
    StrictAnti (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) ∧
      Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atBot (𝓝 1) ∧
      Tendsto (fun α => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k) atTop (𝓝 0) := by
  have hA : mA ≤ N := by omega
  have hB : mB ≤ N := by omega
  exact ⟨cdf_strictAnti hA hLx hxU, cdf_tendsto_atBot hA hLx hB, cdf_tendsto_atTop hA hB hxU⟩

/-- **The median interval.** Let $N$, $m_A$, $m_B$ be natural numbers, $L = \max(m_A + m_B - N, 0)$
and $U = \min(m_A, m_B)$, and for a real $a$ and a natural number $x$ let
$F(x, a) = \sum_{k \le x} P_a(X = k)$, where $P_a(X = k)$ is the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$, and $G(x, a) = \sum_{k=x}^{U} P_a(X = k)$. Call
$x$ a median of $X$ under $a$ when $F(x, a) \ge 1/2$ and $G(x, a) \ge 1/2$. For every natural number
$x$ with $L < x < U$, which forces $m_A, m_B \le N$:

- there are unique reals $a_-$ and $a_+$ with $F(x - 1, a_-) = 1/2$ and $F(x, a_+) = 1/2$, and
  $a_- < a_+$;
- for every real $a$, $x$ is a median of $X$ under $a$ exactly when $F(x, a) \ge 1/2$ and
  $F(x - 1, a) \le 1/2$;
- the set of the $a$ under which $x$ is a median of $X$ is the closed interval $[a_-, a_+]$, and its
  interior is the open interval $(a_-, a_+)$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Advances: The median interval", (3), which states, for
$L < x < U$, that the largest open interval of the parameters under which $x$ is a quantile of order
$p$ is $(F(x-1,\cdot)^{-1}(p), F(x,\cdot)^{-1}(p))$, and calls it for $p = 1/2$ the median interval;
the characterization of medians, the closed interval and the proofs are derived here. -/
theorem extHypergeom_median_set_eq_Icc {x : ℕ} (hLx : mA + mB - N < x) (hxU : x < min mA mB) :
    ∃ a b : ℝ, a < b ∧
      ∑ k ∈ range x, extHypergeom N mA mB a k = 1 / 2 ∧
      (∀ a', ∑ k ∈ range x, extHypergeom N mA mB a' k = 1 / 2 → a' = a) ∧
      ∑ k ∈ range (x + 1), extHypergeom N mA mB b k = 1 / 2 ∧
      (∀ b', ∑ k ∈ range (x + 1), extHypergeom N mA mB b' k = 1 / 2 → b' = b) ∧
      (∀ α, (1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          1 / 2 ≤ ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k) ↔
        (1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          ∑ k ∈ range x, extHypergeom N mA mB α k ≤ 1 / 2)) ∧
      {α | 1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          1 / 2 ≤ ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k} = Set.Icc a b ∧
      interior {α | 1 / 2 ≤ ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
          1 / 2 ≤ ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k} = Set.Ioo a b := by
  have hA : mA ≤ N := by omega
  have hB : mB ≤ N := by omega
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have hLy : mA + mB - N ≤ y := by omega
  have hyU : y < min mA mB := by omega
  obtain ⟨a, ha, hau⟩ := existsUnique_cdf_eq hA hB hLy hyU (p := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨b, hb, hbu⟩ := existsUnique_cdf_eq hA hB (le_of_lt hLx) hxU (p := 1 / 2) (by norm_num)
    (by norm_num)
  have hy := cdf_strictAnti hA hLy hyU
  have hx := cdf_strictAnti hA (le_of_lt hLx) hxU
  have hiff : ∀ α, (1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k ∧
      1 / 2 ≤ ∑ k ∈ Icc (y + 1) (min mA mB), extHypergeom N mA mB α k) ↔
      (1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k ∧
        ∑ k ∈ range (y + 1), extHypergeom N mA mB α k ≤ 1 / 2) := by
    intro α
    have := sum_range_add_sum_Icc hA hB (y + 1) α
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hset : {α | 1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k ∧
      1 / 2 ≤ ∑ k ∈ Icc (y + 1) (min mA mB), extHypergeom N mA mB α k} = Set.Icc a b := by
    ext α
    have e1 : (∑ k ∈ range (y + 1), extHypergeom N mA mB α k ≤ 1 / 2) ↔ a ≤ α := by
      rw [← ha]; exact hy.le_iff_ge
    have e2 : (1 / 2 ≤ ∑ k ∈ range (y + 1 + 1), extHypergeom N mA mB α k) ↔ α ≤ b := by
      rw [← hb]; exact hx.le_iff_ge
    rw [Set.mem_ofPred_eq, hiff α, Set.mem_Icc, e1, e2, and_comm]
  have hab : a < b := by
    have hpos : 0 < extHypergeom N mA mB b (y + 1) := by
      rw [extHypergeom, ite_eq_left (mem_Icc.2 ⟨le_of_lt hLx, le_of_lt hxU⟩)]
      exact div_pos (mul_pos (weight_pos hA (mem_Icc.2 ⟨le_of_lt hLx, le_of_lt hxU⟩))
        (exp_pos _)) (denom_pos hA hB b)
    have h1 : ∑ k ∈ range (y + 1), extHypergeom N mA mB b k < 1 / 2 := by
      rw [← hb, Finset.sum_range_succ _ (y + 1)]
      linarith
    rw [← ha] at h1
    exact hy.lt_iff_gt.1 h1
  refine ⟨a, b, hab, ha, hau, hb, hbu, hiff, hset, ?_⟩
  rw [hset, interior_Icc]

/-- **At the extreme counts the likelihood has no maximum.** Let $N$, $m_A$, $m_B$ be natural
numbers, with $L = \max(m_A + m_B - N, 0) < U = \min(m_A, m_B)$, which forces $m_A, m_B \le N$, and
for a real $a$ and a natural number $k$ let $P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$, and $0$ for other $k$. Then:

- $a \mapsto P_a(X = L)$ is strictly decreasing and tends to $1$ as $a \to -\infty$;
- $a \mapsto P_a(X = U)$ is strictly increasing and tends to $1$ as $a \to \infty$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Special handling of the most extreme co-occurrences", which
states that at the counts $L$ and $U$ the extended-real-valued maximiser of (2) is $-\infty$ and
$+\infty$; the proof is derived here. -/
theorem extHypergeom_likelihood_extremes (hLU : mA + mB - N < min mA mB) :
    StrictAnti (fun α => extHypergeom N mA mB α (mA + mB - N)) ∧
      Tendsto (fun α => extHypergeom N mA mB α (mA + mB - N)) atBot (𝓝 1) ∧
      StrictMono (fun α => extHypergeom N mA mB α (min mA mB)) ∧
      Tendsto (fun α => extHypergeom N mA mB α (min mA mB)) atTop (𝓝 1) := by
  have hA : mA ≤ N := by omega
  have hB : mB ≤ N := by omega
  set L := mA + mB - N
  set U := min mA mB
  have hL : ∀ α, extHypergeom N mA mB α L = ∑ k ∈ range (L + 1), extHypergeom N mA mB α k := by
    intro α
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => extHypergeom_eq_zero (by
      rw [mem_range] at hk; rw [mem_Icc]; omega), zero_add]
  have hU : ∀ α, extHypergeom N mA mB α U =
      1 - ∑ k ∈ range (U - 1 + 1), extHypergeom N mA mB α k := by
    intro α
    have := sum_range_add_sum_Icc hA hB U α
    rw [Finset.Icc_self, sum_singleton] at this
    rw [Nat.sub_add_cancel (by omega : 1 ≤ U)]
    linarith
  have hLL : L ≤ L := le_rfl
  have hU1 : L ≤ U - 1 := by omega
  have hU1' : U - 1 < U := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β h
    simp only [hL]
    exact cdf_strictAnti hA hLL hLU h
  · simp only [hL]
    exact cdf_tendsto_atBot hA hLL hB
  · intro α β h
    simp only [hU]
    have := cdf_strictAnti hA hU1 hU1' h
    simp only at this
    linarith
  · simp only [hU]
    have := (cdf_tendsto_atTop hA hB hU1').const_sub 1
    simpa using this

/-- **The test-inverted confidence interval.** Let $m_A, m_B \le N$, $L = \max(m_A + m_B - N, 0)$,
$U = \min(m_A, m_B)$ and $\gamma > 0$, and for a real $a$ and natural numbers $k$, $x$ let
$P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$, $F(x, a) = \sum_{k \le x} P_a(X = k)$ and
$G(x, a) = \sum_{k=x}^{U} P_a(X = k)$. The equal-tailed test of level $\gamma$ of the parameter
value $a_0$ rejects $x$ when $F(x, a_0) \le \gamma/2$ or $G(x, a_0) \le \gamma/2$, and the
confidence set of $x$ is $C(x) = \{a : F(x, a) > \gamma/2,\ G(x, a) > \gamma/2\}$, the $a_0$ whose
test does not reject $x$. Then:

- for reals $a < b$ and $L \le x < y \le U$, $P_b(X = x)/P_a(X = x) < P_b(X = y)/P_a(X = y)$;
- for every real $a_0$, the set of the natural numbers $x$ with $F(x, a_0) \le \gamma/2$ contains,
  with each of its elements $x$, every natural number $y \le x$, and the set of the $x$ with
  $G(x, a_0) \le \gamma/2$ contains, with each of its elements $x$, every natural number $y \ge x$;
- for every natural number $x$, $C(x)$ contains every real between two of its elements;
- for every real $a$, $\sum_{x \in \{L, \dots, U\},\ a \in C(x)} P_a(X = x) \ge 1 - \gamma$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "Advances: Four types of confidence intervals", (4), which
states, for this family, the monotone likelihood ratio, that the equal-tailed test rejects for
$X \le k_1$ or $X \ge k_2$, that the inverted confidence set is an interval and that its probability
of covering the parameter is at least $1 - \gamma$; the proofs are derived here. -/
theorem extHypergeom_testInverted_interval (hA : mA ≤ N) (hB : mB ≤ N) {γ : ℝ} (hγ : 0 < γ) :
    (∀ α β : ℝ, α < β → ∀ x ∈ Icc (mA + mB - N) (min mA mB), ∀ y ∈ Icc (mA + mB - N) (min mA mB),
      x < y → extHypergeom N mA mB β x / extHypergeom N mA mB α x <
        extHypergeom N mA mB β y / extHypergeom N mA mB α y) ∧
    (∀ α₀ : ℝ,
      IsLowerSet {x : ℕ | ∑ k ∈ range (x + 1), extHypergeom N mA mB α₀ k ≤ γ / 2} ∧
      IsUpperSet {x : ℕ | ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α₀ k ≤ γ / 2}) ∧
    (∀ x : ℕ, Set.OrdConnected {α | γ / 2 < ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
      γ / 2 < ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k}) ∧
    (∀ α : ℝ, 1 - γ ≤ ∑ x ∈ (Icc (mA + mB - N) (min mA mB)).filter (fun x =>
      γ / 2 < ∑ k ∈ range (x + 1), extHypergeom N mA mB α k ∧
        γ / 2 < ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k), extHypergeom N mA mB α x) := by
  set S := Icc (mA + mB - N) (min mA mB)
  have hnn : ∀ α k, 0 ≤ extHypergeom N mA mB α k := fun α k => extHypergeom_nonneg _ _ _ _ _
  refine ⟨fun α β hαβ x hx y hy hxy => ?_, fun α₀ => ⟨?_, ?_⟩, fun x => ?_, fun α => ?_⟩
  · -- monotone likelihood ratio
    set Dα := ∑ j ∈ S, (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) with hDα
    set Dβ := ∑ j ∈ S, (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * β) with hDβ
    have h1 : 0 < Dα := denom_pos hA hB α
    have h2 : 0 < Dβ := denom_pos hA hB β
    have hrat : ∀ z ∈ S, extHypergeom N mA mB β z / extHypergeom N mA mB α z =
        exp (z * (β - α)) * (Dα / Dβ) := by
      intro z hz
      have hw := weight_pos hA hz
      have hpα : extHypergeom N mA mB α z =
          (mA.choose z * (N - mA).choose (mB - z) : ℝ) * exp (z * α) / Dα := by
        rw [extHypergeom, ite_eq_left hz]
      have hpβ : extHypergeom N mA mB β z =
          (mA.choose z * (N - mA).choose (mB - z) : ℝ) * exp (z * β) / Dβ := by
        rw [extHypergeom, ite_eq_left hz]
      rw [hpα, hpβ, show (z : ℝ) * β = z * α + z * (β - α) by ring, exp_add]
      have := exp_pos ((z : ℝ) * α)
      field_simp
      exact div_self hw.ne'
    rw [hrat x hx, hrat y hy]
    refine mul_lt_mul_of_pos_right (exp_lt_exp.2 ?_) (div_pos h1 h2)
    have : (x : ℝ) < y := by exact_mod_cast hxy
    nlinarith
  · intro a b hba ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hnn α₀ k) ha
    exact range_subset_range.2 (by omega)
  · intro a b hab ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hnn α₀ k) ha
    exact Icc_subset_Icc_left hab
  · have h1 : IsLowerSet {α : ℝ | γ / 2 < ∑ k ∈ range (x + 1), extHypergeom N mA mB α k} :=
      fun a b hba ha => lt_of_lt_of_le ha (cdf_antitone hA hB x hba)
    have h2 : IsUpperSet {α : ℝ | γ / 2 < ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k} :=
      fun a b hab ha => lt_of_lt_of_le ha (upper_monotone hA hB x hab)
    exact h1.ordConnected.inter h2.ordConnected
  · -- coverage
    set F := fun x => ∑ k ∈ range (x + 1), extHypergeom N mA mB α k
    set G := fun x => ∑ k ∈ Icc x (min mA mB), extHypergeom N mA mB α k
    set T₁ := S.filter fun x => F x ≤ γ / 2
    set T₂ := S.filter fun x => G x ≤ γ / 2
    have hT₁ : ∑ x ∈ T₁, extHypergeom N mA mB α x ≤ γ / 2 := by
      rcases T₁.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; linarith
      · have hm := T₁.max'_mem h
        have hsub : T₁ ⊆ range (T₁.max' h + 1) := fun z hz =>
          mem_range.2 (Nat.lt_succ_of_le (T₁.le_max' z hz))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn α k) ?_
        exact (mem_filter.1 hm).2
    have hT₂ : ∑ x ∈ T₂, extHypergeom N mA mB α x ≤ γ / 2 := by
      rcases T₂.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; linarith
      · have hm := T₂.min'_mem h
        have hsub : T₂ ⊆ Icc (T₂.min' h) (min mA mB) := fun z hz =>
          mem_Icc.2 ⟨T₂.min'_le z hz, (mem_Icc.1 (mem_filter.1 hz).1).2⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn α k) ?_
        exact (mem_filter.1 hm).2
    have htot := sum_extHypergeom hA hB α
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x => γ / 2 < F x ∧ γ / 2 < G x) (fun x => extHypergeom N mA mB α x)
    have hsub : S.filter (fun x => ¬ (γ / 2 < F x ∧ γ / 2 < G x)) ⊆ T₁ ∪ T₂ := by
      intro z hz
      rw [mem_filter, not_and_or, not_lt, not_lt] at hz
      rcases hz.2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hz.1, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hz.1, h⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn α k
    have hunion := Finset.sum_union_inter (s₁ := T₁) (s₂ := T₂)
      (f := fun x => extHypergeom N mA mB α x)
    have hinter : 0 ≤ ∑ x ∈ T₁ ∩ T₂, extHypergeom N mA mB α x :=
      Finset.sum_nonneg fun k _ => hnn α k
    change ∑ x ∈ S.filter (fun x => γ / 2 < F x ∧ γ / 2 < G x), extHypergeom N mA mB α x +
      ∑ x ∈ S.filter (fun x => ¬ (γ / 2 < F x ∧ γ / 2 < G x)), extHypergeom N mA mB α x =
        ∑ x ∈ S, extHypergeom N mA mB α x at hsplit
    change 1 - γ ≤ ∑ x ∈ S.filter (fun x => γ / 2 < F x ∧ γ / 2 < G x), extHypergeom N mA mB α x
    linarith

end Results

end ProbabilityTheory
