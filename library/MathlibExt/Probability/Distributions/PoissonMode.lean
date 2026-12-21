/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Algebra.Order.SuccPred
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Statistics.PoissonLikelihood

/-!
# Modes and moment series of the Poisson law

For a mean `r ≥ 0`, the Poisson law `poissonMeasure r` gives each natural number `n` the mass
`p n = e^{-r} r ^ n / n!`, and consecutive masses satisfy `p (n + 1) = p n * r / (n + 1)`.

## Main results

* `strictMonoOn_poissonMeasure_real_singleton`, `strictAntiOn_poissonMeasure_real_singleton`: the
  masses increase strictly over the `n` with `n < r` and, for `r > 0`, decrease strictly over the
  `n` with `r < n + 1`.
* `poissonMeasure_real_singleton_lt_floor`: a mean that is not a natural number has the unique
  mode `⌊r⌋`.
* `poissonMeasure_real_singleton_modes_of_eq_natCast`: a positive natural mean `m` has exactly
  the two modes `m - 1` and `m`.
* `hasSum_natCast_mul_poissonMeasure_real_singleton`,
  `hasSum_sq_sub_mul_poissonMeasure_real_singleton`: the mean and the second centered moment, as
  convergent series of masses, both equal `r`.
* `integral_sum_ite_eq_of_hasLaw_poissonMeasure`: for finitely many natural-valued random
  variables with this law, independent or not, the integral of the number of them equal to `n` is
  their number times `p n`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

-- The likelihood recursion `poissonLik_succ` of `MathlibExt.Probability.Statistics`, read for
-- `poissonMeasure`.
private lemma poissonMeasure_real_singleton_add_one (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n + 1} = (poissonMeasure r).real {n} * r / (n + 1) := by
  have h := MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_succ (r : ℝ) n
  unfold MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik at h
  rwa [poissonMeasure_real_singleton, poissonMeasure_real_singleton]

/-- **Poisson masses rise below the mean.** For a mean $r \ge 0$, the Poisson law of mean $r$
gives each natural number $n$ the mass $p_n = e^{-r} r^n / n!$. These masses are strictly
increasing on the natural numbers below $r$: if $m < n$ and $n < r$, then $p_m < p_n$.

Source: derived here. -/
theorem strictMonoOn_poissonMeasure_real_singleton (r : ℝ≥0) :
    StrictMonoOn (fun n : ℕ ↦ (poissonMeasure r).real {n}) {n : ℕ | (n : ℝ) < r} := by
  refine strictMonoOn_of_lt_add_one ⟨fun a _ b hb x hx ↦ ?_⟩ fun a _ _ ha ↦ ?_
  · have hb' : (b : ℝ) < r := hb
    have hxb : (x : ℝ) ≤ b := by exact_mod_cast hx.2
    change (x : ℝ) < r
    linarith
  · have ha' : (a : ℝ) + 1 < r := by simpa using ha
    have hr : (0 : ℝ) < r := by
      have := Nat.cast_nonneg (α := ℝ) a
      linarith
    have hp : 0 < (poissonMeasure r).real {a} :=
      poissonMeasure_real_singleton_pos a (NNReal.coe_pos.mp hr)
    rw [poissonMeasure_real_singleton_add_one, lt_div_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ha' hp

/-- **Poisson masses fall above the mean.** For a mean $r > 0$, the Poisson law of mean $r$ gives
each natural number $n$ the mass $p_n = e^{-r} r^n / n!$. These masses are strictly decreasing on
the natural numbers $n$ with $r < n + 1$: if $m < n$ and $r < m + 1$, then $p_n < p_m$.

Source: derived here. -/
theorem strictAntiOn_poissonMeasure_real_singleton {r : ℝ≥0} (hr : 0 < r) :
    StrictAntiOn (fun n : ℕ ↦ (poissonMeasure r).real {n}) {n : ℕ | (r : ℝ) < n + 1} := by
  refine strictAntiOn_of_add_one_lt ⟨fun a ha b _ x hx ↦ ?_⟩ fun a _ ha _ ↦ ?_
  · have ha' : (r : ℝ) < a + 1 := ha
    have hax : (a : ℝ) ≤ x := by exact_mod_cast hx.1
    change (r : ℝ) < x + 1
    linarith
  · have ha' : (r : ℝ) < a + 1 := ha
    have hp : 0 < (poissonMeasure r).real {a} := poissonMeasure_real_singleton_pos a hr
    rw [poissonMeasure_real_singleton_add_one, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ha' hp

/-- **Unique mode of a Poisson law with a mean that is not an integer.** Let $r \ge 0$ be a mean
that is not a natural number, let $\lfloor r \rfloor$ be the largest natural number at most $r$,
and let the Poisson law of mean $r$ give each natural number $n$ the mass $p_n = e^{-r} r^n / n!$.
Then $\lfloor r \rfloor$ is its unique mode: $p_n < p_{\lfloor r \rfloor}$ for every natural
number $n \ne \lfloor r \rfloor$.

Source: derived here. -/
theorem poissonMeasure_real_singleton_lt_floor {r : ℝ≥0} (hr : ∀ m : ℕ, (r : ℝ) ≠ m) {n : ℕ}
    (hn : n ≠ ⌊(r : ℝ)⌋₊) :
    (poissonMeasure r).real {n} < (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  have hfl : (⌊(r : ℝ)⌋₊ : ℝ) < r := (Nat.floor_le r.2).lt_of_ne (hr _).symm
  rcases hn.lt_or_gt with h | h
  · exact strictMonoOn_poissonMeasure_real_singleton r (lt_trans (Nat.cast_lt.mpr h) hfl) hfl h
  · have hr0 : 0 < r := by
      have := hr 0
      rw [Nat.cast_zero] at this
      exact lt_of_le_of_ne r.2 (fun h ↦ this (by exact_mod_cast h.symm))
    have hlt : (r : ℝ) < ⌊(r : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
    exact strictAntiOn_poissonMeasure_real_singleton hr0 hlt
      (hlt.trans (by gcongr)) h

/-- **The two modes of a Poisson law with a positive integer mean.** Let $m$ be a positive natural
number and let the Poisson law of mean $m$ give each natural number $n$ the mass
$p_n = e^{-m} m^n / n!$. Then $p_{m-1} = p_m$, and $p_n < p_m$ for every natural number $n$ other
than $m - 1$ and $m$.

Source: derived here. -/
theorem poissonMeasure_real_singleton_modes_of_eq_natCast {r : ℝ≥0} {m : ℕ} (hm : 0 < m)
    (hr : (r : ℝ) = m) :
    (poissonMeasure r).real {m - 1} = (poissonMeasure r).real {m} ∧
      ∀ n : ℕ, n ≠ m - 1 → n ≠ m → (poissonMeasure r).real {n} < (poissonMeasure r).real {m} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  simp only [Nat.add_sub_cancel]
  have hr0 : 0 < r := by
    rw [← NNReal.coe_pos, hr]
    positivity
  have heq : (poissonMeasure r).real {k} = (poissonMeasure r).real {k + 1} := by
    rw [poissonMeasure_real_singleton_add_one, hr]
    push_cast
    field_simp
  refine ⟨heq, fun n hk hk1 ↦ ?_⟩
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rw [← heq]
    exact strictMonoOn_poissonMeasure_real_singleton r
      (show (n : ℝ) < r by rw [hr]; push_cast; exact_mod_cast h.trans (Nat.lt_succ_self k))
      (show (k : ℝ) < r by rw [hr]; push_cast; linarith) h
  · have h' : k + 1 < n := lt_of_le_of_ne h (Ne.symm hk1)
    exact strictAntiOn_poissonMeasure_real_singleton hr0
      (show (r : ℝ) < (k + 1 : ℕ) + 1 by rw [hr]; push_cast; linarith)
      (show (r : ℝ) < n + 1 by rw [hr]; push_cast; exact_mod_cast (h'.trans (Nat.lt_succ_self n)))
      h'

/-- **The Poisson mean as a series.** For a mean $r \ge 0$, let the Poisson law of mean $r$ give
each natural number $n$ the mass $p_n = e^{-r} r^n / n!$. The series $\sum_n n\,p_n$ converges, with
sum $r$.

Source: derived here. -/
theorem hasSum_natCast_mul_poissonMeasure_real_singleton (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (poissonMeasure r).real {n}) r := by
  have h := hasSum_integral_poissonMeasure (integrable_natCast_poissonMeasure r)
  rw [integral_natCast_poissonMeasure] at h
  convert h using 1
  funext n
  rw [poissonMeasure_real_singleton, smul_eq_mul, mul_comm]

/-- **The Poisson variance as a series.** For a mean $r \ge 0$, let the Poisson law of mean $r$
give each natural number $n$ the mass $p_n = e^{-r} r^n / n!$. The series
$\sum_n (n - r)^2\,p_n$ converges, with sum $r$.

Source: derived here. -/
theorem hasSum_sq_sub_mul_poissonMeasure_real_singleton (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) - r) ^ 2 * (poissonMeasure r).real {n}) r := by
  have h₀ : HasSum (fun n : ℕ ↦ (poissonMeasure r).real {n}) 1 := by
    simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have h₂ := hasSum_integral_poissonMeasure (integrable_natCast_sq_poissonMeasure r)
  rw [integral_natCast_sq_poissonMeasure] at h₂
  have h₂' : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (poissonMeasure r).real {n}) (r + r ^ 2) := by
    convert h₂ using 1
    funext n
    rw [poissonMeasure_real_singleton, smul_eq_mul, mul_comm]
  have h := (h₂'.sub ((hasSum_natCast_mul_poissonMeasure_real_singleton r).mul_left
    (2 * (r : ℝ)))).add (h₀.mul_left ((r : ℝ) ^ 2))
  convert h using 1
  · funext n
    ring
  · ring

/-- **Integral of the number of Poisson counts equal to a value.** Let $(\Omega, P)$ be a measure
space, let $\iota$ be a finite index set, and for each $i \in \iota$ let
$X_i \colon \Omega \to \mathbb{N}$ be almost everywhere measurable with image measure
$P \circ X_i^{-1}$ equal to the Poisson law of mean $r \ge 0$, which gives each natural number $k$
the mass $p_k = e^{-r} r^k / k!$. The $X_i$ need not be independent. Then for every natural number
$n$, the integral over $\Omega$ of the number of indices $i$ with $X_i = n$ is $|\iota|\,p_n$,
where $|\iota|$ is the number of indices.

Source: derived here. -/
theorem integral_sum_ite_eq_of_hasLaw_poissonMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℕ} {r : ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (poissonMeasure r) P) (n : ℕ) :
    ∫ ω, (∑ i, if X i ω = n then (1 : ℝ) else 0) ∂P =
      Fintype.card ι * (poissonMeasure r).real {n} := by
  set f : ℕ → ℝ := fun k ↦ if k = n then 1 else 0 with hf
  have hfi : f = ({n} : Set ℕ).indicator 1 := by
    funext k
    simp [hf, Set.indicator, eq_comm]
  have hint : Integrable f (poissonMeasure r) := by
    rw [hfi]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton n)
  have hone (i : ι) : ∫ ω, f (X i ω) ∂P = (poissonMeasure r).real {n} := by
    change ∫ ω, (f ∘ X i) ω ∂P = _
    rw [(hX i).integral_comp hint.aestronglyMeasurable, hfi,
      integral_indicator_one (measurableSet_singleton n)]
  change ∫ ω, (∑ i, f (X i ω)) ∂P = _
  rw [integral_finsetSum (f := fun i ω ↦ f (X i ω)) _ fun i _ ↦ (hX i).integrable_comp hint]
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ProbabilityTheory
