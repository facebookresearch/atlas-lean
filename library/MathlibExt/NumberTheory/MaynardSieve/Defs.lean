/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs

/-!
# Maynard's sieve: statements

* `IsSmoothMaynardProfile`: the smooth profiles `F` for which Maynard's sieve weights are built
  here: closed support in the interior of Maynard's simplex and `I_k(F) ≠ 0`.
* `MaynardAsymptotics`: the existence, for every admissible set of shifts and every smooth profile,
  of non-negative weights whose two sieve sums `S₁` and `S₂` have the limits of Maynard's
  Proposition 4.1. It is the hypothesis taken by
  `MathlibExt.NumberTheory.GPYMaynard.infinite_lt_primeShiftCount_of_maynard_asymptotics`. It does
  not fix the weights, so on its own it is a statement about the primes, not a sieve estimate;
  `MathlibExt.NumberTheory.MaynardSieve.maynardAsymptotics_of_level` proves it from a level of
  distribution by building Maynard's weights.

Maynard's Proposition 4.1 takes a smooth `F` supported on the simplex `R_k` with `I_k(F) ≠ 0` and
`J_k^{(m)}(F) ≠ 0` for each `m`. The profiles here have closed support in the interior of `R_k`
(a restriction), but need only `I_k(F) ≠ 0`: a profile may have `J_k^{(m)}(F) = 0` for some or all
`m`, and `k = 0` is allowed. These two extensions are derived here, not taken from the paper.

## References

* [J. Maynard, *Small gaps between primes* (Proposition 4.1)][maynard2015smallgaps]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology MathlibExt.NumberTheory.GPYMaynard

/-- **Smooth Maynard profile.** A function $F : \mathbb{R}^k \to \mathbb{R}$ is a smooth Maynard
profile if it is infinitely differentiable, its closed support lies in the interior of Maynard's
simplex $R_k = \{x \in [0, \infty)^k : x_1 + \dots + x_k \le 1\}$, and $I_k(F) \ne 0$. Nothing is
asked of $J_k^{(m)}(F)$, and $k = 0$ is allowed. For example, for $k = 1$ the derivative $F$ of a
nonconstant smooth function with compact support in $(0, 1)$ is a smooth Maynard profile with
$I_1(F) > 0$ and $J_1^{(1)}(F) = 0$.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.1)][maynard2015smallgaps]; the
interior-support condition is a restriction made here, and allowing $J_k^{(m)}(F) = 0$ and
$k = 0$ are extensions derived here.

Source claims: Proposition 4.1 takes a fixed smooth $F$ supported on $R_k$ and assumes both
$I_k(F) \ne 0$ and $J_k^{(m)}(F) \ne 0$ for each $m$. -/
def IsSmoothMaynardProfile (k : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ tsupport F ⊆ interior (maynardSimplex k) ∧ maynardI k F ≠ 0

/-- **Weights with Maynard's sieve asymptotics at level $\theta$.** For every admissible set $H$
of $k$ non-negative integers, every smooth Maynard profile $F$ and every $\delta$ with
$0 < \delta < \theta / 2$, there are weights $w_N(n) \ge 0$ and a normalisation $B(N)$, positive
for all large $N$, with
$$\frac{1}{B(N)} \sum_{N \le n < 2N} w_N(n) \to I_k(F), \qquad
\frac{1}{B(N)} \sum_{N \le n < 2N} \Bigl(\sum_{h \in H} 1_{\mathbb{P}}(n + h)\Bigr) w_N(n) \to
\Bigl(\frac{\theta}{2} - \delta\Bigr) \sum_{m=1}^{k} J_k^{(m)}(F).$$
The weights are not fixed, and $F$ ranges over all smooth Maynard profiles, including those with
some $J_k^{(m)}(F) = 0$; the case $k = 0$ (no shifts) is included.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.1)][maynard2015smallgaps]; this is
the conclusion of that proposition in existential form, and the cases with some
$J_k^{(m)}(F) = 0$ and the case $k = 0$ are extensions derived here.

Source claims: Proposition 4.1 concerns Maynard's specific sieve weights, supported on
$n \equiv \nu_0 \pmod W$, with $R = N^{\theta/2 - \delta}$ and
$B(N) = \varphi(W)^k N (\log R)^k / W^{k+1}$, assuming that the primes have exponent of distribution
$\theta$, that $F$ is smooth and supported on $R_k$, and that $I_k(F) \ne 0$ and
$J_k^{(m)}(F) \ne 0$ for each $m$. -/
def MaynardAsymptotics (θ : ℝ) : Prop :=
  ∀ (k : ℕ) (H : Finset ℕ), H.card = k →
    MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) →
    ∀ F : (Fin k → ℝ) → ℝ, IsSmoothMaynardProfile k F → ∀ δ : ℝ, 0 < δ → δ < θ / 2 →
      ∃ (w : ℕ → ℕ → ℝ) (B : ℕ → ℝ), (∀ N n, 0 ≤ w N n) ∧ (∀ᶠ N in atTop, 0 < B N) ∧
        Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), w N n) / B N) atTop
          (𝓝 (maynardI k F)) ∧
        Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount H n : ℝ) * w N n) / B N)
          atTop (𝓝 ((θ / 2 - δ) * ∑ m, maynardJ k m F))

end MathlibExt.NumberTheory.MaynardSieve
