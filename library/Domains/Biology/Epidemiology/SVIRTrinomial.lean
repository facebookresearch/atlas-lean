/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The chain-binomial SVIR step

This file formalizes the finite count law for a cohort of susceptibles. It distinguishes
cell probabilities from the formulas as printed in the source. The one-step law is conditional
on the current state, and individual categorical outcomes in that cohort are independent.

Source: D. Wanduku, *On a family of stochastic SVIR influenza epidemic models and maximum
likelihood estimation*, <https://arxiv.org/abs/1901.05315v1>, §§3–4 and 6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace Domains.Biology.Epidemiology.SVIRTrinomial

/-- The probability that a susceptible is infected after `N` independent contacts,
each infectious with probability `q`. Conditional on the infectious contacts,
transmissions are independent with probability `p` each. For homogeneous mixing,
`q = I(t-1)/(n-1)` in a population of size `n > 1`.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equation (4.4). -/
noncomputable def infectionProbability (N : ℕ) (p q : ℝ) : ℝ := 1 - (1 - p * q) ^ N

/-- With `p,q ∈ [0,1]`, the per-susceptible infection probability is the complement of
zero successes in the binomial law for `N` contacts with success probability `p*q`.

Derived here by specializing the binomial measure at zero.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equation (4.4). -/
theorem infectionProbability_eq_one_sub_binomial_zero (N : ℕ) (p q : unitInterval) :
    infectionProbability N p q =
      1 - (ProbabilityTheory.binomial N ⟨(p : ℝ) * q, mul_nonneg p.2.1 q.2.1, by
        calc (p : ℝ) * q ≤ 1 * q := mul_le_mul_of_nonneg_right p.2.2 q.2.1
          _ ≤ 1 := by simpa using q.2.2⟩).real {0} := by
  rw [binomial_real_singleton]
  simp [infectionProbability]

/-- For `p,q ∈ [0,1]`, the vaccination probability from `N` independent contacts, each
infectious with probability `q`, where conditional on the infectious contacts the
transmissions are independent with probability `p` each. At least one contact is
infectious, none transmits, and conditional on this event vaccination occurs
with probability `φ`.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equation (4.5). -/
noncomputable def vaccinationSum (N : ℕ) (p q φ : ℝ) : ℝ :=
  φ * ∑ j ∈ Finset.range N,
    (q * (1 - p)) ^ (j + 1) * (1 - q) ^ (N - (j + 1)) * (N.choose (j + 1) : ℝ)

/-- The corrected closed form of the contact-driven vaccination cell under the
same independence and conditional vaccination assumptions as `vaccinationSum`.
It excludes the case of zero infectious contacts, left in the expression in (4.6).

Derived here from the contact-count sum, equation (4.5).

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equations (4.5)–(4.6). -/
noncomputable def vaccinationProbability (N : ℕ) (p q φ : ℝ) : ℝ :=
  φ * ((1 - p * q) ^ N - (1 - q) ^ N)

/-- The positive-contact sum (4.5) equals the binomial expansion with the zero-contact
term removed, for all real `p`, `q`, and `φ` and natural `N`.

Derived here by separating the `j = 0` summand in the binomial theorem.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equation (4.5) for the original sum. -/
theorem vaccinationSum_eq (N : ℕ) (p q φ : ℝ) :
    vaccinationSum N p q φ = vaccinationProbability N p q φ := by
  have h := add_pow (q * (1 - p)) (1 - q) N
  rw [Finset.sum_range_succ'] at h
  have ha : q * (1 - p) + (1 - q) = 1 - p * q := by ring
  rw [ha] at h
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  unfold vaccinationSum vaccinationProbability
  linear_combination -φ * h

/-- The simplification printed in (4.6) exceeds the contact-driven sum (4.5) by exactly
`φ * (1 - q)^N`. In particular the two are unequal whenever that term is positive.

Derived here from the corrected evaluation of (4.5).

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equations (4.5)–(4.6) as printed. -/
theorem printedVaccination_sub_sum (N : ℕ) (p q φ : ℝ) :
    φ * (1 - p * q) ^ N - vaccinationSum N p q φ = φ * (1 - q) ^ N := by
  rw [vaccinationSum_eq, vaccinationProbability]
  ring

/-- Two specified cells determine a probability vector `(v, i, 1 - v - i)` when
`v,i` are nonnegative and their sum is at most one.

Derived here: the bound on the sum is the nonnegativity of the remaining cell.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 4.1, the three cells. -/
def ValidCells (v i : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ i ∧ v + i ≤ 1

/-- The corrected fixed-contact cells form a probability vector for probabilities
`p`, `q`, and `φ` in `[0,1]`.

Derived here from the two noninfection and zero-contact powers.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, equations (4.4)–(4.5). -/
theorem validCells_fixedContacts (N : ℕ) (p q φ : unitInterval) :
    ValidCells (vaccinationProbability N p q φ) (infectionProbability N p q) := by
  have hpq : 0 ≤ (p : ℝ) * q := mul_nonneg p.2.1 q.2.1
  have hpqle : (p : ℝ) * q ≤ q := by
    simpa using mul_le_mul_of_nonneg_right p.2.2 q.2.1
  have hq₀ : 0 ≤ 1 - (q : ℝ) := sub_nonneg.2 q.2.2
  have hqle : 1 - (q : ℝ) ≤ 1 - p * q := by linarith
  have hpow : (1 - (q : ℝ)) ^ N ≤ (1 - p * q) ^ N := pow_le_pow_left₀ hq₀ hqle _
  have hD : 0 ≤ (1 - p * (q : ℝ)) ^ N - (1 - (q : ℝ)) ^ N := sub_nonneg.2 hpow
  have hR : (1 - (p : ℝ) * q) ^ N ≤ 1 :=
    pow_le_one₀ (hq₀.trans hqle) (by linarith)
  have hV := mul_le_mul_of_nonneg_right φ.2.2 hD
  have hs : 0 ≤ (1 - (q : ℝ)) ^ N := pow_nonneg hq₀ _
  refine ⟨mul_nonneg φ.2.1 hD, sub_nonneg.2 hR, ?_⟩
  dsimp [infectionProbability, vaccinationProbability]
  linarith

/-- Trinomial cell mass for `y` vaccinations and `z` infections in a cohort of size `s`.
The probability interpretation requires valid cells `v`, `i`, and `1-v-i`, and
independent categorical outcomes across the cohort conditional on the current state, each with
these cell probabilities.
The mass is zero if `y+z > s`. The coefficient is Mathlib's multinomial coefficient.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorems 3.1 and 4.1. -/
noncomputable def transitionMass (s : ℕ) (v i : ℝ) (y z : ℕ) : ℝ :=
  if y + z ≤ s then
    ([y, z, s - y - z].multinomial : ℝ) * v ^ y * i ^ z * (1 - v - i) ^ (s - y - z)
  else 0

/-- For possible counts, the trinomial coefficient is the product of the two successive
binomial coefficients, first choosing vaccinated people and then infected people.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 4.1, equations (4.7)–(4.8). -/
theorem transitionMass_eq_choose {s y z : ℕ} (hyz : y + z ≤ s) (v i : ℝ) :
    transitionMass s v i y z =
      (s.choose y : ℝ) * ((s - y).choose z : ℝ) * v ^ y * i ^ z * (1 - v - i) ^ (s - y - z) := by
  have hy : y + (s - y) = s := by omega
  have h₂ : z + (s - y - z) = s - y := by omega
  have hnil : ([] : List ℕ).multinomial = 1 := by
    simp [List.multinomial, Finsupp.multinomial_eq]
  simp [transitionMass, hyz, List.multinomial_cons, hy, h₂, hnil]

private theorem choose_product_swap (s y z : ℕ) :
    s.choose y * (s - y).choose z = s.choose z * (s - z).choose y := by
  have hy : y ≤ y + z := by omega
  have hz : z ≤ y + z := by omega
  have hsym : (y + z).choose y = (y + z).choose z := by
    rw [← Nat.choose_symm hy]
    congr 1
    omega
  calc
    _ = s.choose (y + z) * (y + z).choose y := by
      simpa using (Nat.choose_mul (n := s) hy).symm
    _ = s.choose (y + z) * (y + z).choose z := by rw [hsym]
    _ = _ := by simpa using Nat.choose_mul (n := s) hz

private theorem transitionMass_swap (s : ℕ) (v i : ℝ) (y z : ℕ) :
    transitionMass s v i y z = transitionMass s i v z y := by
  by_cases h : y + z ≤ s
  · rw [transitionMass_eq_choose h, transitionMass_eq_choose (by omega : z + y ≤ s)]
    have hs : s - y - z = s - z - y := by omega
    have hp : 1 - v - i = 1 - i - v := by ring
    have hc : (s.choose y : ℝ) * ((s - y).choose z : ℝ) =
        (s.choose z : ℝ) * ((s - z).choose y : ℝ) := by
      exact_mod_cast choose_product_swap s y z
    rw [hs, hp, hc]
    ring
  · have h' : ¬ z + y ≤ s := by omega
    simp [transitionMass, h, h']

/-- Summing out the infected count gives the binomial law for the vaccinated count.
The marginal formula is for `y ≤ s`; counts above `s` have zero mass. The identity
is algebraic for an arbitrary other cell `i`; valid cells give the summands their
interpretation under the stated individual categorical law.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 4.1, marginal laws. -/
theorem sum_transitionMass_vaccinated {s y : ℕ} (hy : y ≤ s) (v : unitInterval) (i : ℝ) :
    (∑ z ∈ Finset.range (s - y + 1), transitionMass s v i y z) =
      (ProbabilityTheory.binomial s v).real {y} := by
  calc
    _ = ((s.choose y : ℝ) * (v : ℝ) ^ y) *
        ∑ z ∈ Finset.range (s - y + 1),
          i ^ z * (1 - v - i) ^ (s - y - z) * ((s - y).choose z : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_range] at hz
      rw [transitionMass_eq_choose (by omega)]
      ring
    _ = _ := by
      rw [← add_pow, binomial_real_singleton]
      have h : i + (1 - (v : ℝ) - i) = 1 - v := by ring
      rw [h]

/-- Summing out the vaccinated count gives the binomial law for the infected count.
The marginal formula is for `z ≤ s`; counts above `s` have zero mass. The identity
is algebraic for an arbitrary other cell `v`; valid cells give the summands their
interpretation under the stated individual categorical law.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 4.1, marginal laws. -/
theorem sum_transitionMass_infected {s z : ℕ} (hz : z ≤ s) (v : ℝ) (i : unitInterval) :
    (∑ y ∈ Finset.range (s - z + 1), transitionMass s v i y z) =
      (ProbabilityTheory.binomial s i).real {z} := by
  simp_rw [transitionMass_swap s v i]
  exact sum_transitionMass_vaccinated hz i v

/-- For nonnegative cells summing to one, every trinomial mass is nonnegative and the
sum over possible counts is one, including for a cohort of size zero.

Derived here using the vaccinated marginal and the binomial theorem.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Theorem 4.1 for the trinomial law. -/
theorem transitionMass_probability {v i : ℝ} (h : ValidCells v i) (s : ℕ) :
    (∀ y z, 0 ≤ transitionMass s v i y z) ∧
      (∑ y ∈ Finset.range (s + 1), ∑ z ∈ Finset.range (s - y + 1),
        transitionMass s v i y z) = 1 := by
  obtain ⟨hv, hi, hsum⟩ := h
  have hstay : 0 ≤ 1 - v - i := by linarith
  constructor
  · intro y z
    unfold transitionMass
    split <;> positivity
  · let pV : unitInterval := ⟨v, hv, by linarith⟩
    have hV y (hy : y ∈ Finset.range (s + 1)) :
        (∑ z ∈ Finset.range (s - y + 1), transitionMass s v i y z) =
          v ^ y * (1 - v) ^ (s - y) * (s.choose y : ℝ) := by
      rw [Finset.mem_range] at hy
      rw [sum_transitionMass_vaccinated (by omega) pV i, binomial_real_singleton]
      change (s.choose y : ℝ) * v ^ y * (1 - v) ^ (s - y) = _
      ring
    rw [Finset.sum_congr rfl hV, ← add_pow]
    ring

/-- For real `p,q` and a Poisson law of mean `λ`, the expectation of `(1 - p*q)^n` is
`exp(-λ*p*q)`. Suppose moreover that `p,q ∈ [0,1]`, that conditional on the contact count
`N` the contacts are independent and each infectious with probability `q`, and that
conditional on the infectious contacts the transmissions are independent with probability
`p` each. Then for a Poisson contact count of mean `λ` this expectation is the probability
of no infection, and its complement gives the infection cell.

Derived here from Mathlib's Poisson integral and the exponential series.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, Lemma 4.1, equations (4.15)–(4.17). -/
theorem poisson_escape (rate : ℝ≥0) (p q : ℝ) :
    (∫ n : ℕ, (1 - p * q) ^ n ∂(poissonMeasure rate)) = Real.exp (-(rate : ℝ) * p * q) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    _ = Real.exp (-(rate : ℝ)) *
        ∑' n : ℕ, ((rate : ℝ) * (1 - p * q)) ^ n / (n.factorial : ℝ) := by
      rw [← tsum_mul_left]
      congr with n
      rw [mul_pow]
      ring
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((rate : ℝ) * (1 - p * q))).tsum_eq,
        ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

/-- Under the independent contact and transmission hypotheses of `poisson_escape`, with
`r = p λ q`, if conditional on escape the vaccination probability over one period is
`1 - exp(-μ)`, `μ ≥ 0`, the cells are `exp(-r)(1-exp(-μ))`, `1-exp(-r)`,
and `exp(-r) exp(-μ)`. These form a valid vector for the same trinomial law.

Derived here by multiplying the vaccination probability by the infection-escape probability.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, (4.15), (4.18), and Theorem 4.2;
(4.18) supplies the vaccination clock, not the unconditional vaccination cell. -/
theorem validCells_poisson (r μ : ℝ) (hr : 0 ≤ r) (hμ : 0 ≤ μ) :
    ValidCells (Real.exp (-r) * (1 - Real.exp (-μ))) (1 - Real.exp (-r)) ∧
      1 - Real.exp (-r) * (1 - Real.exp (-μ)) - (1 - Real.exp (-r)) =
        Real.exp (-r) * Real.exp (-μ) := by
  have hR := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hM := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ)
  have hprod := mul_nonneg (Real.exp_pos (-r)).le (Real.exp_pos (-μ)).le
  exact ⟨⟨mul_nonneg (Real.exp_pos (-r)).le (sub_nonneg.2 hM), sub_nonneg.2 hR,
    by linarith⟩, by ring⟩

/-- With both Poisson rate products equal to one, the printed unconditional interpretation
of (4.18) leaves the susceptible cell equal to `2 exp(-1) - 1`, which is negative.
Thus the three printed cells need not form a probability vector.

Derived here by computing the residual and using `exp(1) > 2`.

Source: Wanduku, <https://arxiv.org/abs/1901.05315v1>, (4.15), (4.18), and Theorem 4.2
as printed. -/
theorem printedPoisson_cells_negative :
    1 - (1 - Real.exp (-1)) - (1 - Real.exp (-1)) = 2 * Real.exp (-1) - 1 ∧
      2 * Real.exp (-1) - 1 < 0 := by
  constructor
  · ring
  · have h : 2 < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    rw [Real.exp_neg, sub_neg]
    simpa [div_eq_mul_inv] using (div_lt_one (Real.exp_pos 1)).2 h

end Domains.Biology.Epidemiology.SVIRTrinomial
