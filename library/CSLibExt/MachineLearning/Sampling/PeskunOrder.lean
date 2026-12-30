/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.MCMCConvergence
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
import MathlibExt.Probability.DirichletForm.LogSobolevGap

/-!
# Peskun's order for reversible chains on a finite set: Metropolis–Hastings and Barker rules

The average of $f$ along a Markov chain with transition matrix $P$ and stationary law $\pi$
estimates the mean $\pi(f) = \sum_x \pi(x) f(x)$. Its asymptotic variance, the limit of $n$ times
the variance of the average over $n$ steps, can be written for an irreducible chain in detailed
balance with $\pi$ (Kemeny and Snell 1960) with a solution $g$ of the Poisson equation
$g - Pg = \bar f$, where $\bar f = f - \pi(f)$:
$v(P, f) = 2\langle \bar f, g\rangle_\pi - \langle \bar f, \bar f\rangle_\pi$, with
$\langle u, w\rangle_\pi = \sum_x \pi(x) u(x) w(x)$. This number is studied here; the limit is not.
Among the chains with the same stationary law, for which ones is it smaller?

* `asymptoticVariance`: the number $v(P, f)$, defined from a solution of the Poisson equation, and
  $0$ when there is none.
* `asymptoticVariance_eq_of_poisson`: for a stochastic matrix $P$ in detailed balance with
  nonnegative weights $\pi$, every solution $g$ of the Poisson equation gives
  $v(P, f) = 2\langle \bar f, g\rangle_\pi - \langle \bar f, \bar f\rangle_\pi$, and
  $\langle \bar f, g\rangle_\pi$ is the largest value of $2\langle \bar f, h\rangle_\pi - E_P(h)$
  over all functions $h$, where $E_P(h) = \frac12 \sum_{x, y} \pi(x) P(x, y) (h(x) - h(y))^2$.
* `asymptoticVariance_le_of_offDiag_le`: if $P$ and $Q$ are stochastic matrices in detailed balance
  with nonnegative weights $\pi$, $Q(x, y) \le P(x, y)$ for all $x \ne y$, and both Poisson
  equations have solutions, then $E_Q \le E_P$ and $v(P, f) \le v(Q, f)$.
* `asymptoticVariance_mhMatrix_le`: for a target law $\pi$ with full support on a finite set and a
  proposal $Q$, let a chain move from $x$ to $y \ne x$ with probability $Q(x, y) a(x, y)$, where
  $0 \le a \le 1$ and $\pi(x) Q(x, y) a(x, y) = \pi(y) Q(y, x) a(y, x)$. If the Poisson equations of
  this chain and of the Metropolis–Hastings chain have solutions, the Metropolis–Hastings chain
  moves at least as often off the diagonal and its asymptotic variance is at most that of the other
  chain.
* `asymptoticVariance_barker`: for the same target and proposal, with Barker's acceptance
  probability $\pi(y) Q(y, x) / (\pi(x) Q(x, y) + \pi(y) Q(y, x))$ and solutions of both Poisson
  equations, $v_{MH} \le v_B \le 2 v_{MH} + \operatorname{Var}_\pi(f)$.

**Reading.** For a target law with full support on a finite set and any proposal, among the chains
that accept the proposed moves with probabilities in $[0, 1]$ and are in detailed balance with the
target, the Metropolis–Hastings chain has the least asymptotic variance, provided the Poisson
equations have solutions. For such a target and proposal, and when both Poisson equations have
solutions, the asymptotic variance of Barker's rule is at most twice that of the Metropolis–Hastings
chain plus the variance of $f$ under the target. With two states, the uniform law and the proposal
that moves to the other state, the Metropolis–Hastings chain has asymptotic variance $0$ for the
indicator of a state and Barker's rule has $1/4$, its variance: the upper bound is attained (an
example in the tests).

## References

* P. H. Peskun, *Optimum Monte-Carlo sampling using Markov chains*, Biometrika 60 (1973).
* A. A. Barker, *Monte Carlo calculations of the radial distribution functions for a proton–electron
  plasma*, Australian Journal of Physics 18 (1965).
* W. K. Hastings, *Monte Carlo sampling methods using Markov chains and their applications*,
  Biometrika 57 (1970).
* K. Łatuszyński and G. O. Roberts, *CLTs and asymptotic variance of time-sampled Markov chains*,
  Methodology and Computing in Applied Probability 15 (2013).
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960.
* C. Sherlock, *Reversible Markov chains: variational representations and ordering*, arXiv preprint
  (2018).
* A. Mira, *Ordering and improving the performance of Monte Carlo Markov chains*, Statistical
  Science 16 (2001).
-/

@[expose] public section

noncomputable section

open Finset Matrix ProbabilityTheory MathlibExt.Probability
open MathlibExt.Probability.AbsoluteSpectralGap
open scoped ENNReal

namespace Cslib.MachineLearning.Sampling

variable {S : Type*} [Fintype S] [DecidableEq S]

open Classical in
/-- **Asymptotic variance of a chain on a finite set, from a solution of the Poisson equation.** For
weights $\pi$, a matrix $P$ and a function $f$ on a finite set, let
$\bar f = f - \sum_y \pi(y) f(y)$ and $\langle u, w\rangle_\pi = \sum_x \pi(x) u(x) w(x)$. If the
Poisson equation $g - Pg = \bar f$ has a solution $g$, then
$v(P, f) = 2\langle \bar f, g\rangle_\pi - \langle \bar f, \bar f\rangle_\pi$ for a chosen solution;
otherwise $v(P, f) = 0$. For a stochastic matrix in detailed balance with nonnegative weights $\pi$,
every solution gives the same value.

Source: in substance, the expression of the asymptotic variance of a finite irreducible chain, the
limit of $n$ times the variance of the average of $f$ over $n$ steps, through a solution of the
Poisson equation is in J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960.
That limit is not proved here. -/
def asymptoticVariance (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  let c : S → ℝ := fun x => f x - ∑ y, π y * f y
  if h : ∃ g : S → ℝ, g - P *ᵥ g = c then
    2 * weightedPairing π c h.choose - weightedPairing π c c
  else 0

/-- **Matrix of the chain of a proposal with acceptance probabilities.** For a real matrix $q$ and
real numbers $a(x, y)$ on a finite set, the entry from $x$ to $y \ne x$ is $q(x, y) a(x, y)$ and the
diagonal entry at $x$ is $1 - \sum_{z \ne x} q(x, z) a(x, z)$. When $q$ is a stochastic matrix of
proposal probabilities and $0 \le a \le 1$, these are the probabilities of a move from $x$ to $y$
and of staying at $x$.

Source: this form of a chain is that of W. K. Hastings, *Monte Carlo sampling methods using Markov
chains and their applications*, Biometrika 57 (1970). -/
def acceptanceMatrix (q : Matrix S S ℝ) (a : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => if x = y then 1 - ∑ z ∈ univ.erase x, q x z * a x z else q x y * a x y

/-- **Barker's acceptance probability.** For real weights $\pi$ and a real matrix $q$, the number
$\pi(y) q(y, x) / (\pi(x) q(x, y) + \pi(y) q(y, x))$, and $0$ when the denominator is $0$. For
nonnegative weights and a stochastic matrix $q$ of proposal probabilities, it is the probability
with which Barker's rule accepts a move from $x$ to $y$.

Source: A. A. Barker, *Monte Carlo calculations of the radial distribution functions for a
proton–electron plasma*, Australian Journal of Physics 18 (1965). -/
def barkerAcceptance (π : S → ℝ) (q : Matrix S S ℝ) (x y : S) : ℝ :=
  π y * q y x / (π x * q x y + π y * q y x)

omit [Fintype S] in
-- Detailed balance passes from a matrix to its generator.
private lemma isDetailedBalance_generator {π : S → ℝ} {P : Matrix S S ℝ}
    (h : IsDetailedBalance π P) : IsDetailedBalance π (P - 1) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp [Matrix.sub_apply, hxy, Ne.symm hxy, h x y]

-- Against a solution of the Poisson equation, the pairing with its right-hand side is the
-- bilinear Dirichlet form.
private lemma weightedPairing_eq_form {π : S → ℝ} {P : Matrix S S ℝ}
    (hrev : IsDetailedBalance π P) {c g : S → ℝ} (hg : g - P *ᵥ g = c) (h : S → ℝ) :
    weightedPairing π c h = DirichletForm.form π (P - 1) h g := by
  rw [DirichletForm.form_eq_neg_sum_mul_mulVec (isDetailedBalance_generator hrev),
    weightedPairing_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : g x - (P *ᵥ g) x = c x := congrFun hg x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, ← hx]
  ring

-- Domination off the diagonal compares the Dirichlet forms.
private lemma form_le_form {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) {P Q : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hQ : Q ∈ rowStochastic ℝ S)
    (hle : ∀ x y, x ≠ y → Q x y ≤ P x y) (u : S → ℝ) :
    DirichletForm.form π (Q - 1) u u ≤ DirichletForm.form π (P - 1) u u := by
  rw [DirichletForm.form_sub_one π (sum_row_of_mem_rowStochastic hP),
    DirichletForm.form_sub_one π (sum_row_of_mem_rowStochastic hQ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (by norm_num)
  by_cases hxy : x = y
  · subst hxy; simp
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle x y hxy) (hπ x)) (mul_self_nonneg (u x - u y))

-- The Dirichlet form of a stochastic matrix expands like a square.
private lemma form_expand {π : S → ℝ} {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (u v : S → ℝ) :
    DirichletForm.form π (P - 1) (u - v) (u - v) = DirichletForm.form π (P - 1) u u -
      2 * DirichletForm.form π (P - 1) u v + DirichletForm.form π (P - 1) v v := by
  simp only [DirichletForm.form_sub_one π (sum_row_of_mem_rowStochastic hP), Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- **For a stochastic matrix in detailed balance with nonnegative weights, every solution of the
Poisson equation gives the asymptotic variance, and it maximizes a quadratic functional.** Let $P$
be a stochastic matrix on a finite set in detailed balance with weights $\pi \ge 0$, let $f$ be a
function, $\bar f = f - \sum_y \pi(y) f(y)$, and let $g$ solve $g - Pg = \bar f$. With
$\langle u, w\rangle_\pi = \sum_x \pi(x) u(x) w(x)$ and the Dirichlet form
$E_P(h) = \frac12 \sum_{x, y} \pi(x) P(x, y) (h(x) - h(y))^2$:

1. $v(P, f) = 2\langle \bar f, g\rangle_\pi - \langle \bar f, \bar f\rangle_\pi$;
2. $2\langle \bar f, h\rangle_\pi - E_P(h) \le \langle \bar f, g\rangle_\pi$ for every function $h$;
3. equality holds at $h = g$.

Source: in substance, the expression of item 1 is in J. G. Kemeny and J. L. Snell, *Finite Markov
Chains*, Van Nostrand, 1960, and the variational form of items 2 and 3 in C. Sherlock, *Reversible
Markov chains: variational representations and ordering*, arXiv preprint (2018); see also A. Mira,
*Ordering and improving the performance of Monte Carlo Markov chains*, Statistical Science 16
(2001). Derived here: the independence of the choice of the solution, and the proofs for nonnegative
weights. -/
theorem asymptoticVariance_eq_of_poisson {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) (f g : S → ℝ)
    (hg : g - P *ᵥ g = fun x => f x - ∑ y, π y * f y) :
    asymptoticVariance π P f = 2 * weightedPairing π (fun x => f x - ∑ y, π y * f y) g -
        weightedPairing π (fun x => f x - ∑ y, π y * f y) (fun x => f x - ∑ y, π y * f y) ∧
      (∀ h : S → ℝ, 2 * weightedPairing π (fun x => f x - ∑ y, π y * f y) h -
        DirichletForm.form π (P - 1) h h ≤ weightedPairing π (fun x => f x - ∑ y, π y * f y) g) ∧
      2 * weightedPairing π (fun x => f x - ∑ y, π y * f y) g - DirichletForm.form π (P - 1) g g =
        weightedPairing π (fun x => f x - ∑ y, π y * f y) g := by
  set c : S → ℝ := fun x => f x - ∑ y, π y * f y with hc
  have hex : ∃ g : S → ℝ, g - P *ᵥ g = c := ⟨g, hg⟩
  have hgg : DirichletForm.form π (P - 1) g g = weightedPairing π c g :=
    (weightedPairing_eq_form hrev hg g).symm
  refine ⟨?_, fun h => ?_, by rw [hgg]; ring⟩
  · have hex' : ∃ g : S → ℝ, g - P *ᵥ g = fun x => f x - ∑ y, π y * f y := ⟨g, hg⟩
    have e : asymptoticVariance π P f =
        2 * weightedPairing π c hex.choose - weightedPairing π c c := by
      simp only [asymptoticVariance]
      rw [dite_eq_left hex']
    rw [e, weightedPairing_eq_form hrev hg, weightedPairing_eq_form hrev hex.choose_spec g,
      DirichletForm.form_comm]
  · have hnn := DirichletForm.form_sub_one_self_nonneg hπ
      (mem_rowStochastic_iff_sum.1 hP).1 (mem_rowStochastic_iff_sum.1 hP).2 (h - g)
    rw [form_expand hP, ← weightedPairing_eq_form hrev hg h, hgg] at hnn
    linarith

/-- **Peskun's order: for stochastic matrices on a finite set in detailed balance with the same
nonnegative weights, whose Poisson equations have solutions, more moves off the diagonal never give
a larger asymptotic variance.** Let $P$ and $Q$ be stochastic matrices on a finite set, both in
detailed balance with weights $\pi \ge 0$, with $Q(x, y) \le P(x, y)$ for all $x \ne y$. Let $f$ be
a function and assume that both Poisson equations $g - Pg = \bar f$ and $h - Qh = \bar f$ have
solutions, where $\bar f = f - \sum_y \pi(y) f(y)$. Then:

1. $E_Q(u) \le E_P(u)$ for every function $u$, where
   $E_P(u) = \frac12 \sum_{x, y} \pi(x) P(x, y) (u(x) - u(y))^2$;
2. $v(P, f) \le v(Q, f)$.

Source: in substance, P. H. Peskun, *Optimum Monte-Carlo sampling using Markov chains*, Biometrika
60 (1973). -/
theorem asymptoticVariance_le_of_offDiag_le {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {P Q : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) (hQ : Q ∈ rowStochastic ℝ S)
    (hPr : IsDetailedBalance π P) (hQr : IsDetailedBalance π Q)
    (hle : ∀ x y, x ≠ y → Q x y ≤ P x y) (f g h : S → ℝ)
    (hg : g - P *ᵥ g = fun x => f x - ∑ y, π y * f y)
    (hh : h - Q *ᵥ h = fun x => f x - ∑ y, π y * f y) :
    (∀ u, DirichletForm.form π (Q - 1) u u ≤ DirichletForm.form π (P - 1) u u) ∧
      asymptoticVariance π P f ≤ asymptoticVariance π Q f := by
  refine ⟨form_le_form hπ hP hQ hle, ?_⟩
  obtain ⟨eP, -, hPg⟩ := asymptoticVariance_eq_of_poisson hπ hP hPr f g hg
  obtain ⟨eQ, hQv, -⟩ := asymptoticVariance_eq_of_poisson hπ hQ hQr f h hh
  rw [eP, eQ]
  have h1 := hQv g
  have h2 := form_le_form hπ hP hQ hle g
  linarith

-- Twice a solution of the Poisson equation solves the Poisson equation of the lazy chain.
private lemma lazy_poisson {P : Matrix S S ℝ} {c g : S → ℝ} (hg : g - P *ᵥ g = c) :
    (fun x => 2 * g x) - ((1 / 2 : ℝ) • (1 + P)) *ᵥ (fun x => 2 * g x) = c := by
  rw [← hg, show (fun x => 2 * g x) = (2 : ℝ) • g from rfl, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec]
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

-- The lazy chain has twice the asymptotic variance plus the variance.
private lemma asymptoticVariance_lazyTransition {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x)
    {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (f g : S → ℝ) (hg : g - P *ᵥ g = fun x => f x - ∑ y, π y * f y) :
    asymptoticVariance π ((1 / 2 : ℝ) • (1 + P)) f = 2 * asymptoticVariance π P f +
      weightedPairing π (fun x => f x - ∑ y, π y * f y) (fun x => f x - ∑ y, π y * f y) := by
  obtain ⟨hL, hLr⟩ := PoincareMixing.lazy_mem_rowStochastic_and_detailedBalance hP hrev
  have hg2 := lazy_poisson hg
  rw [(asymptoticVariance_eq_of_poisson hπ hL hLr f _ hg2).1,
    (asymptoticVariance_eq_of_poisson hπ hP hrev f g hg).1]
  simp only [weightedPairing_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype S] [DecidableEq S] in
-- The Metropolis–Hastings matrix is in detailed balance with the target.
private lemma isDetailedBalance_mhMatrix (π : PMF S) (Q : S → PMF S) :
    IsDetailedBalance (fun x => (π x).toReal) (mhMatrix π Q) := by
  intro x y
  have h := congrArg ENNReal.toReal (mh_detailedBalance π Q x y)
  simp only [ENNReal.toReal_mul] at h
  exact h

omit [Fintype S] [DecidableEq S] in
-- Off the diagonal, the target mass times the Metropolis–Hastings move is the smaller of the two
-- proposal flows.
private lemma mul_mhMatrix_of_ne (π : PMF S) (Q : S → PMF S) {x y : S} (hxy : x ≠ y) :
    (π x).toReal * mhMatrix π Q x y =
      min ((π x).toReal * (Q x y).toReal) ((π y).toReal * (Q y x).toReal) := by
  have h : π x * mhStep π Q x y = min (π x * Q x y) (π y * Q y x) := by
    rw [mhStep_apply_of_ne hxy, ← mul_assoc, mhAccept,
      mul_min_one_div (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_min
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul] at h'
  exact h'

-- A proposal with acceptance probabilities in `[0, 1]` gives a stochastic matrix.
private lemma acceptanceMatrix_mem (Q : S → PMF S) {a : S → S → ℝ} (ha0 : ∀ x y, 0 ≤ a x y)
    (ha1 : ∀ x y, a x y ≤ 1) :
    acceptanceMatrix (fun x y => (Q x y).toReal) a ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      simp only [acceptanceMatrix, Matrix.of_apply, ite_true, sub_nonneg]
      calc ∑ z ∈ univ.erase x, (Q x z).toReal * a x z ≤ ∑ z ∈ univ.erase x, (Q x z).toReal :=
            Finset.sum_le_sum fun z _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (ha1 x z)
        _ ≤ ∑ z, (Q x z).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => ENNReal.toReal_nonneg
        _ = 1 := sum_toReal_pmf (Q x)
    · simp only [acceptanceMatrix, Matrix.of_apply, hxy, ite_false]
      exact mul_nonneg ENNReal.toReal_nonneg (ha0 x y)
  · have hoff : ∑ z ∈ univ.erase x, acceptanceMatrix (fun x y => (Q x y).toReal) a x z =
        ∑ z ∈ univ.erase x, (Q x z).toReal * a x z :=
      Finset.sum_congr rfl fun z hz => by
        simp [acceptanceMatrix, (Finset.ne_of_mem_erase hz).symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hoff]
    simp [acceptanceMatrix]

-- Detailed balance of the flows gives detailed balance of the matrix.
private lemma isDetailedBalance_acceptanceMatrix {π : S → ℝ} {q : Matrix S S ℝ}
    {a : S → S → ℝ} (hbal : ∀ x y, π x * q x y * a x y = π y * q y x * a y x) :
    IsDetailedBalance π (acceptanceMatrix q a) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [acceptanceMatrix, Matrix.of_apply, hxy, Ne.symm hxy, ite_false]
    rw [← mul_assoc, ← mul_assoc, hbal]

/-- **For a target law with full support on a finite set and a proposal, the Metropolis–Hastings
chain has the least asymptotic variance among the chains that accept proposed moves and are in
detailed balance with the target, when the Poisson equations have solutions.** Let $\pi$ be a
probability law on a finite set with $\pi(x) > 0$ for every $x$, let $Q$ be a proposal, and let $a$
be acceptance probabilities with $0 \le a \le 1$ and
$\pi(x) Q(x, y) a(x, y) = \pi(y) Q(y, x) a(y, x)$ for all $x, y$. Let $K$ be the chain that moves
from $x$ to $y \ne x$ with probability $Q(x, y) a(x, y)$, $M$ the Metropolis–Hastings chain, $f$ a
function, and assume that the Poisson equations of $M$ and $K$ for $f - \sum_y \pi(y) f(y)$ have
solutions. Then:

1. $K(x, y) \le M(x, y)$ for all $x \ne y$;
2. $v(M, f) \le v(K, f)$.

Source: in substance, P. H. Peskun, *Optimum Monte-Carlo sampling using Markov chains*, Biometrika
60 (1973). -/
theorem asymptoticVariance_mhMatrix_le {π : PMF S} (hπ : ∀ x, π x ≠ 0) (Q : S → PMF S)
    {a : S → S → ℝ} (ha0 : ∀ x y, 0 ≤ a x y) (ha1 : ∀ x y, a x y ≤ 1)
    (hbal : ∀ x y, (π x).toReal * (Q x y).toReal * a x y =
      (π y).toReal * (Q y x).toReal * a y x)
    (f g h : S → ℝ) (hg : g - mhMatrix π Q *ᵥ g = fun x => f x - ∑ y, (π y).toReal * f y)
    (hh : h - acceptanceMatrix (fun x y => (Q x y).toReal) a *ᵥ h =
      fun x => f x - ∑ y, (π y).toReal * f y) :
    (∀ x y, x ≠ y → acceptanceMatrix (fun x y => (Q x y).toReal) a x y ≤ mhMatrix π Q x y) ∧
      asymptoticVariance (fun x => (π x).toReal) (mhMatrix π Q) f ≤
        asymptoticVariance (fun x => (π x).toReal) (acceptanceMatrix (fun x y => (Q x y).toReal) a)
          f := by
  have hle : ∀ x y, x ≠ y →
      acceptanceMatrix (fun x y => (Q x y).toReal) a x y ≤ mhMatrix π Q x y := by
    intro x y hxy
    have hpos : 0 < (π x).toReal := ENNReal.toReal_pos (hπ x) (PMF.apply_ne_top _ _)
    simp only [acceptanceMatrix, Matrix.of_apply, hxy, ite_false]
    refine le_of_mul_le_mul_left ?_ hpos
    rw [mul_mhMatrix_of_ne π Q hxy]
    refine le_min ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hpos.le ENNReal.toReal_nonneg) (ha1 x y)
    · rw [← mul_assoc, hbal]
      exact mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (ha1 y x)
  exact ⟨hle, (asymptoticVariance_le_of_offDiag_le (fun _ => ENNReal.toReal_nonneg)
    (mhMatrix_mem_rowStochastic π Q) (acceptanceMatrix_mem Q ha0 ha1)
    (isDetailedBalance_mhMatrix π Q) (isDetailedBalance_acceptanceMatrix hbal) hle f g h hg
    hh).2⟩

-- Half the smaller of two nonnegative numbers is at most their product over their sum.
private lemma min_div_two_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min u v / 2 ≤ u * v / (u + v) := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  · rw [le_div_iff₀ hpos]
    rcases le_total u v with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith

/-- **For a target law with full support on a finite set and a proposal, the asymptotic variance of
Barker's rule is between that of Metropolis–Hastings and twice it plus the variance, when both
Poisson equations have solutions.** Let $\pi$ be a probability law on a finite set with $\pi(x) > 0$
for every $x$, let $Q$ be a proposal, $M$ the Metropolis–Hastings chain and $B$ the chain that
accepts a move from $x$ to $y \ne x$ with Barker's probability
$\pi(y) Q(y, x) / (\pi(x) Q(x, y) + \pi(y) Q(y, x))$. Let $f$ be a function and assume that the
Poisson equations of $M$ and $B$ for $f - \sum_y \pi(y) f(y)$ have solutions. Then
$v(M, f) \le v(B, f) \le 2 v(M, f) + \operatorname{Var}_\pi(f)$.

Source: in substance, the first inequality is in P. H. Peskun, *Optimum Monte-Carlo sampling using
Markov chains*, Biometrika 60 (1973), and the second in K. Łatuszyński and G. O. Roberts, *CLTs and
asymptotic variance of time-sampled Markov chains*, Methodology and Computing in Applied Probability
15 (2013); the rule is that of A. A. Barker, *Monte Carlo calculations of the radial distribution
functions for a proton–electron plasma*, Australian Journal of Physics 18 (1965). -/
theorem asymptoticVariance_barker {π : PMF S} (hπ : ∀ x, π x ≠ 0) (Q : S → PMF S)
    (f g h : S → ℝ) (hg : g - mhMatrix π Q *ᵥ g = fun x => f x - ∑ y, (π y).toReal * f y)
    (hh : h - acceptanceMatrix (fun x y => (Q x y).toReal)
        (barkerAcceptance (fun x => (π x).toReal) fun x y => (Q x y).toReal) *ᵥ h =
      fun x => f x - ∑ y, (π y).toReal * f y) :
    asymptoticVariance (fun x => (π x).toReal) (mhMatrix π Q) f ≤
        asymptoticVariance (fun x => (π x).toReal) (acceptanceMatrix (fun x y => (Q x y).toReal)
          (barkerAcceptance (fun x => (π x).toReal) fun x y => (Q x y).toReal)) f ∧
      asymptoticVariance (fun x => (π x).toReal) (acceptanceMatrix (fun x y => (Q x y).toReal)
          (barkerAcceptance (fun x => (π x).toReal) fun x y => (Q x y).toReal)) f ≤
        2 * asymptoticVariance (fun x => (π x).toReal) (mhMatrix π Q) f +
          DirichletForm.weightedVariance (fun x => (π x).toReal) f := by
  set π' : S → ℝ := fun x => (π x).toReal with hπ'
  set q : Matrix S S ℝ := fun x y => (Q x y).toReal with hq
  have hπ0 : ∀ x, 0 ≤ π' x := fun _ => ENNReal.toReal_nonneg
  have hq0 : ∀ x y, 0 ≤ q x y := fun _ _ => ENNReal.toReal_nonneg
  have ha0 : ∀ x y, 0 ≤ barkerAcceptance π' q x y := fun x y =>
    div_nonneg (mul_nonneg (hπ0 y) (hq0 y x))
      (add_nonneg (mul_nonneg (hπ0 x) (hq0 x y)) (mul_nonneg (hπ0 y) (hq0 y x)))
  have ha1 : ∀ x y, barkerAcceptance π' q x y ≤ 1 := fun x y =>
    div_le_one_of_le₀ (le_add_of_nonneg_left (mul_nonneg (hπ0 x) (hq0 x y)))
      (add_nonneg (mul_nonneg (hπ0 x) (hq0 x y)) (mul_nonneg (hπ0 y) (hq0 y x)))
  have hbal : ∀ x y, π' x * q x y * barkerAcceptance π' q x y =
      π' y * q y x * barkerAcceptance π' q y x := by
    intro x y
    simp only [barkerAcceptance]
    rw [add_comm (π' y * q y x)]
    ring
  refine ⟨(asymptoticVariance_mhMatrix_le hπ Q ha0 ha1 hbal f g h hg hh).2, ?_⟩
  -- Barker's matrix dominates the lazy Metropolis–Hastings matrix off the diagonal.
  obtain ⟨hL, hLr⟩ := PoincareMixing.lazy_mem_rowStochastic_and_detailedBalance
    (mhMatrix_mem_rowStochastic π Q) (isDetailedBalance_mhMatrix π Q)
  have hle : ∀ x y, x ≠ y → ((1 / 2 : ℝ) • (1 + mhMatrix π Q)) x y ≤
      acceptanceMatrix q (barkerAcceptance π' q) x y := by
    intro x y hxy
    have hpos : 0 < π' x := ENNReal.toReal_pos (hπ x) (PMF.apply_ne_top _ _)
    simp only [acceptanceMatrix, Matrix.of_apply, hxy, ite_false, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add, smul_eq_mul]
    refine le_of_mul_le_mul_left ?_ hpos
    have e1 : π' x * (1 / 2 * mhMatrix π Q x y) = min (π' x * q x y) (π' y * q y x) / 2 := by
      rw [← mul_mhMatrix_of_ne π Q hxy]; ring
    have e2 : π' x * (q x y * barkerAcceptance π' q x y) =
        π' x * q x y * (π' y * q y x) / (π' x * q x y + π' y * q y x) := by
      simp only [barkerAcceptance]; ring
    rw [e1, e2]
    exact min_div_two_le (mul_nonneg (hπ0 x) (hq0 x y)) (mul_nonneg (hπ0 y) (hq0 y x))
  have hP := (asymptoticVariance_le_of_offDiag_le hπ0 (acceptanceMatrix_mem Q ha0 ha1) hL
    (isDetailedBalance_acceptanceMatrix hbal) hLr hle f h (fun x => 2 * g x) hh
    (lazy_poisson hg)).2
  rw [asymptoticVariance_lazyTransition hπ0 (mhMatrix_mem_rowStochastic π Q)
    (isDetailedBalance_mhMatrix π Q) f g hg] at hP
  rw [DirichletForm.weightedVariance_eq_sum_mul_sq_sub_mean π' f (sum_toReal_pmf π)]
  convert hP using 2
  rw [weightedPairing_eq_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Cslib.MachineLearning.Sampling
