/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Distributional Kolmogorov complexity

This module defines Hirahara's time-bounded distributional Kolmogorov complexity
$\mathrm{dK}^t_\lambda(x \mid \mathcal D)$ and its probabilistic variant
$\mathrm{dpK}^t_\lambda(x \mid \mathcal D)$ (`distributionalKolmogorovComplexity`), for the same
abstract timed execution interface `U` as the probabilistic time-bounded Kolmogorov complexity
`probabilisticTimeBoundedKolmogorovComplexity` (in the namespace
`Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted`): `U d y r t = some x` means that the
program `d`, with auxiliary input `y` and public random string `r`, prints `x` within `t` steps.

* $\mathrm{dK}^t_\lambda(x \mid \mathcal D, r)$ is the least length of a program `d` that, given the
  random string `r`, prints `x` within `t` steps on a sample `y` of $\mathcal D$ with probability
  at least $\lambda$, and infinity when there is no such program.
* $\mathrm{dK}^t_\lambda(x \mid \mathcal D)$ is the same measure for the empty random string.
* For a time bound `τ : ℕ → ℕ`, $\mathrm{dK}^\tau_\lambda(x \mid \mathcal D)$ is
  $\mathrm{dK}^{\tau(n+m)}_\lambda(x \mid \mathcal D)$, where `n = |x|` and $\mathcal D$ is a
  distribution over `m`-bit strings.
* $\mathrm{dpK}^t_\lambda(x \mid \mathcal D)$ is the least `s` such that
  $\mathrm{dK}^t_\lambda(x \mid \mathcal D, r) \le s$ for at least three quarters of the `2^t`
  random strings `r` of length `t`, and infinity when there is no such `s`.

The measures are defined by these formulas, so the laws of the statement hold by `rfl`.

Source: introduced here, for the definitions of S. Hirahara, "Capturing One-Way Functions via
NP-Hardness of Meta-Complexity", STOC 2023, ECCC TR23-037, as the repository page states them;
the interface `U` takes the place of the efficient universal machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Kolmogorov

open scoped ENNReal

/-- **Distributional Kolmogorov complexity and its probabilistic variant.** For an abstract timed
execution interface `U`, construct a quadruple `(dKr, dK, dKfun, dpK)` with values in `ℕ∞`
satisfying, for every time bound `t`, threshold `λ`, string `x`, length `m` and distribution
`D` over `m`-bit strings:

* `dKr t λ x m D r = ⨅ d, ⨅ (_ : λ ≤ Pr_{y ∼ D}[U d y r t = some x]), |d|`, the
  distributional complexity $\mathrm{dK}^t_\lambda(x \mid \mathcal D, r)$ given the random string
  `r`, where the probability is `D.toOuterMeasure` of the set of successful samples and the empty
  infimum is infinity;
* `dK t λ x m D = dKr t λ x m D []`, the time-bounded distributional Kolmogorov complexity
  $\mathrm{dK}^t_\lambda(x \mid \mathcal D)$;
* `dKfun τ λ x m D = dK (τ (|x| + m)) λ x m D` for a time bound `τ : ℕ → ℕ`, the measure
  $\mathrm{dK}^\tau_\lambda(x \mid \mathcal D)$;
* `dpK t λ x m D = ⨅ s : ℕ, ⨅ (_ : 3 * 2^t ≤ 4 * #{r ∈ {0,1}^t | dKr t λ x m D r ≤ s}), s`,
  the probabilistic variant $\mathrm{dpK}^t_\lambda(x \mid \mathcal D)$: the counting inequality
  says exactly that $\Pr_{r \sim \{0,1\}^t}[\mathrm{dK}^t_\lambda(x \mid \mathcal D, r) \le s]
  \ge 3/4$ for the uniform random string `r` of length `t`.

A sample `y : Fin m → Bool` is given to `U` as the list `List.ofFn y`, and so is a random string.
Here `U d y r t = some x` represents printing `x` within `t` steps, with program `d`, auxiliary
input `y`, and public random string `r`, as in the interface of
`probabilisticTimeBoundedKolmogorovComplexity` (in the namespace
`Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted`).
The interface is supplied as a parameter: this declaration does not assert its universality,
time efficiency, or a step-counting implementation. The oracle version
$\mathrm{dK}^{\tau, A}$ of the page is `dKfun` for the interface of an `A`-oracle machine, which
`U` may be. The page takes $\lambda \in (0, 1]$; the formulas are stated for every
`λ : ℝ≥0∞`, and for `λ = 0` every program qualifies, so `dKr` is `0`.

Source: S. Hirahara, "Capturing One-Way Functions via NP-Hardness of Meta-Complexity", STOC
2023, ECCC TR23-037, as the repository page states the definitions, for an efficient universal
machine in place of `U`. -/
noncomputable def distributionalKolmogorovComplexity
    (U : List Bool → List Bool → List Bool → ℕ → Option (List Bool)) :
    {dK : (ℕ → ℝ≥0∞ → List Bool → (m : ℕ) → PMF (Fin m → Bool) → List Bool → ℕ∞) ×
        (ℕ → ℝ≥0∞ → List Bool → (m : ℕ) → PMF (Fin m → Bool) → ℕ∞) ×
        ((ℕ → ℕ) → ℝ≥0∞ → List Bool → (m : ℕ) → PMF (Fin m → Bool) → ℕ∞) ×
        (ℕ → ℝ≥0∞ → List Bool → (m : ℕ) → PMF (Fin m → Bool) → ℕ∞) //
      (∀ (t : ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool))
          (r : List Bool),
        dK.1 t lam x m D r =
          ⨅ (d : List Bool) (_ : lam ≤ D.toOuterMeasure {y | U d (List.ofFn y) r t = some x}),
            (d.length : ℕ∞)) ∧
      (∀ (t : ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)),
        dK.2.1 t lam x m D = dK.1 t lam x m D []) ∧
      (∀ (τ : ℕ → ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)),
        dK.2.2.1 τ lam x m D = dK.2.1 (τ (x.length + m)) lam x m D) ∧
      (∀ (t : ℕ) (lam : ℝ≥0∞) (x : List Bool) (m : ℕ) (D : PMF (Fin m → Bool)),
        dK.2.2.2 t lam x m D =
          ⨅ (s : ℕ) (_ : 3 * 2 ^ t ≤
              4 * Nat.card {r : Fin t → Bool // dK.1 t lam x m D (List.ofFn r) ≤ s}),
            (s : ℕ∞))} :=
  let dKr : ℕ → ℝ≥0∞ → List Bool → (m : ℕ) → PMF (Fin m → Bool) → List Bool → ℕ∞ :=
    fun t lam x _ D r =>
      ⨅ (d : List Bool) (_ : lam ≤ D.toOuterMeasure {y | U d (List.ofFn y) r t = some x}),
        (d.length : ℕ∞)
  ⟨(dKr, fun t lam x m D => dKr t lam x m D [],
      fun τ lam x m D => dKr (τ (x.length + m)) lam x m D [],
      fun t lam x m D => ⨅ (s : ℕ) (_ : 3 * 2 ^ t ≤
          4 * Nat.card {r : Fin t → Bool // dKr t lam x m D (List.ofFn r) ≤ s}),
        (s : ℕ∞)),
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩

end Cslib.Kolmogorov
