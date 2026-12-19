/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.ETC.Concentration
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Concentration for explore-then-commit: tests

* The bound also holds for the event in the source's form,
  `μ̂_i(m) - μ_i - (μ̂_a(m) - μ_a) ≥ Δ`.
* For `a = i` the event is the whole space and the bound is `1`, so the bound is attained.
* For two Gaussian arms with means `1` and `0` and variance `1`, the mean of the first `m` entries
  of arm `0`'s stack is at most that of arm `1` with probability at most `exp (-m / 4)`.
* Non-vacuity at a concrete positive sample count: for the same arms (gap `1`) and `m = 2`, the
  bound is `exp (-1 / 2) < 1`.
* Direct concrete tests of the exported Gaussian fixtures `hasSubgaussianMGF_gaussianReal_sub`
  and `mean_gaussianBandit`, which `RegretTests` also uses.

The tested statement is the bound (6.3) in the proof of Theorem 6.1 of T. Lattimore and
Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401
(pp. 92–93 of the authors' free online edition,
<https://tor-lattimore.com/downloads/book/book.pdf>). The Gaussian fixtures are test material, not
statements of the book.
-/

namespace CSLibExtTest.MachineLearning.ETC.Concentration

open MeasureTheory ProbabilityTheory Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCB Cslib.MachineLearning.ETC

variable {k : ℕ}

/-! ## The event and the edge case `a = i` -/

/-- The bound for the event written as in the source: the centred mean of arm `i` exceeds that of
arm `a` by at least the gap. -/
example (ν : StochasticBandit k)
    (hν : ∀ j, HasSubgaussianMGF (fun x ↦ x - ν.mean j) 1 (ν.law j)) {a i : Fin k}
    (hΔ : 0 ≤ ν.mean a - ν.mean i) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ν.mean a - ν.mean i ≤
          empMean (fun s ↦ x s i) m - ν.mean i - (empMean (fun s ↦ x s a) m - ν.mean a)} ≤
      exp (-(m : ℝ) * (ν.mean a - ν.mean i) ^ 2 / 4) := by
  have hset : {x : ℕ → Fin k → ℝ | ν.mean a - ν.mean i ≤
      empMean (fun s ↦ x s i) m - ν.mean i - (empMean (fun s ↦ x s a) m - ν.mean a)} =
      {x | empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s i) m} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_empMean_le_empMean_le_exp hν hΔ m

/-- For `a = i` the event holds for every stack and the bound is `1`: the bound is attained. -/
example (ν : StochasticBandit k) (a : Fin k) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s a) m} =
      exp (-(m : ℝ) * (ν.mean a - ν.mean a) ^ 2 / 4) := by
  simp

/-! ## Two Gaussian arms -/

/-- **Gaussian rewards with variance $1$ are $1$-subgaussian** (test fixture). For
$\mu \in \mathbb{R}$ and a reward $X$ with the normal law $N(\mu, 1)$ (`gaussianReal μ 1`), the
centred reward $X - \mu$ has a sub-Gaussian moment-generating function (`HasSubgaussianMGF`) with
parameter $1$: $e^{t (X - \mu)}$ is integrable and $E[e^{t (X - \mu)}] \le e^{t^2 / 2}$ for every
real $t$. The Gaussian facts used are pinned Mathlib's (`gaussianReal_map_sub_const`,
`integrable_exp_mul_gaussianReal`, `mgf_id_gaussianReal`).

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; free online edition by the authors,
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Theorem 6.1 (p. 92 of the free
online edition), cited for the purpose of this fixture only: it supplies the
$1$-subgaussian hypothesis of that theorem for Gaussian rewards; the fixture is not taken from the
book. -/
public theorem hasSubgaussianMGF_gaussianReal_sub (μ : ℝ) :
    HasSubgaussianMGF (fun x ↦ x - μ) 1 (gaussianReal μ 1) := by
  rw [← HasSubgaussianMGF.id_map_iff (X := fun x : ℝ ↦ x - μ) (by fun_prop),
    gaussianReal_map_sub_const, sub_self]
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]
  simp

/-- **Gaussian test bandit** (test fixture). For means $\mu_0, \ldots, \mu_{k-1}$
(`μ : Fin k → ℝ`), the stochastic $k$-armed bandit (`StochasticBandit`) whose arm $j$ has the
normal reward law $N(\mu_j, 1)$ (`gaussianReal (μ j) 1`), Mathlib's normal law.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; free online edition by the authors,
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Theorem 6.1 (p. 92 of the free
online edition), cited for the purpose of this fixture only: it is a stochastic bandit of the
kind that theorem treats; the construction is not taken from the book. -/
@[expose] public noncomputable def gaussianBandit (μ : Fin k → ℝ) : StochasticBandit k :=
  ⟨fun j ↦ gaussianReal (μ j) 1, fun _ ↦ inferInstance⟩

/-- **Means of the Gaussian test bandit** (test fixture). For means $\mu_0, \ldots, \mu_{k-1}$
and an arm $j$, the mean reward (`StochasticBandit.mean`) of arm $j$ of `gaussianBandit μ` is
$\mu_j$. The Gaussian fact used is pinned Mathlib's mean of the normal law
(`integral_id_gaussianReal`).

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; free online edition by the authors,
<https://tor-lattimore.com/downloads/book/book.pdf>, Section 6.1, Theorem 6.1 (p. 92 of the free
online edition), cited for the purpose of this fixture only: it identifies the arm means
$\mu_j$ of that theorem for the Gaussian test bandit; the fixture is not taken from the book. -/
public theorem mean_gaussianBandit (μ : Fin k → ℝ) (j : Fin k) :
    (gaussianBandit μ).mean j = μ j :=
  integral_id_gaussianReal

/-- For two Gaussian arms with means `1` and `0`, the mean of the first `m` entries of arm `0`'s
stack is at most that of arm `1` with probability at most `exp (-m / 4)`. -/
example (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (gaussianBandit ![(1 : ℝ), 0]).law).real
        {x | empMean (fun s ↦ x s 0) m ≤ empMean (fun s ↦ x s 1) m} ≤ exp (-(m : ℝ) / 4) := by
  have h := measureReal_empMean_le_empMean_le_exp (ν := gaussianBandit ![(1 : ℝ), 0])
    (fun j ↦ by rw [mean_gaussianBandit]; exact hasSubgaussianMGF_gaussianReal_sub _)
    (a := 0) (i := 1) (by simp [mean_gaussianBandit]) m
  simpa [mean_gaussianBandit] using h

/-- Non-vacuity at a concrete positive sample count: for the two Gaussian arms with means $1$ and
$0$ (gap $\Delta = 1$) and $m = 2$ samples from each, the probability that the mean of arm $0$'s
two entries is at most that of arm $1$ is at most $e^{-1/2}$, and $e^{-1/2} < 1$. -/
example :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (gaussianBandit ![(1 : ℝ), 0]).law).real
        {x | empMean (fun s ↦ x s 0) 2 ≤ empMean (fun s ↦ x s 1) 2} ≤ exp (-(1 : ℝ) / 2) ∧
      exp (-(1 : ℝ) / 2) < 1 := by
  refine ⟨?_, Real.exp_lt_one_iff.2 (by norm_num)⟩
  have h := measureReal_empMean_le_empMean_le_exp (ν := gaussianBandit ![(1 : ℝ), 0])
    (fun j ↦ by rw [mean_gaussianBandit]; exact hasSubgaussianMGF_gaussianReal_sub _)
    (a := 0) (i := 1) (by simp [mean_gaussianBandit]) 2
  refine h.trans_eq ?_
  norm_num [mean_gaussianBandit]

/-! ## Direct tests of the exported Gaussian fixtures -/

/-- `hasSubgaussianMGF_gaussianReal_sub` at mean $3$ and $t = 2$: for $X \sim N(3, 1)$,
$E[e^{2 (X - 3)}] \le e^2$. -/
example : mgf (fun x ↦ x - (3 : ℝ)) (gaussianReal 3 1) 2 ≤ exp 2 := by
  refine ((hasSubgaussianMGF_gaussianReal_sub 3).mgf_le 2).trans_eq ?_
  norm_num

/-- `mean_gaussianBandit` for the two arms with means $1$ and $0$. -/
example :
    (gaussianBandit ![(1 : ℝ), 0]).mean 0 = 1 ∧ (gaussianBandit ![(1 : ℝ), 0]).mean 1 = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [mean_gaussianBandit]

/-- `gaussianBandit` has the prescribed reward laws: arm $1$ of the two arms with means $1$ and $0$
has law $N(0, 1)$. -/
example : (gaussianBandit ![(1 : ℝ), 0]).law 1 = gaussianReal 0 1 := by
  simp [gaussianBandit]

end CSLibExtTest.MachineLearning.ETC.Concentration
