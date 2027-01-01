/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Defs

/-!
# Intermediate statements for the Guth–Maynard large values estimate

Each statement below is a step of the proof, named so that the reductions between them
can be proved before the steps themselves.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex

/-- **Mean value theorem at well-spaced points.** There is an absolute constant $C$ such
that for every natural $N \ge 1$, complex $b_n$, reals $T_0$ and $T \ge 1$ and every
$1$-separated finite set $W \subseteq [T_0, T_0 + T]$,
$$\sum_{t \in W} \Bigl|\sum_{N \le n \le 2N} b_n n^{it}\Bigr|^2
\le C (T + N) \sum_{N \le n \le 2N} |b_n|^2.$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1)][guth2024largevalues], which uses the classical mean value theorem for Dirichlet
polynomials. -/
@[expose] public def MeanValueBound : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (W : Finset ℝ), 1 ≤ N → 1 ≤ T →
    (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖ ^ 2 ≤
      C * (T + N) * ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ^ 2

/-- **Montgomery–Halász–Huxley large values estimate.** For every $\varepsilon > 0$ there is
$C$ such that for $1 \le N \le T$, $1$-bounded $b_n$, $V > 0$ and every $1$-separated finite
$W \subseteq [0, T]$ on which $|\sum_{N \le n \le 2N} b_n n^{it}| \ge V$,
$|W| \le C T^{\varepsilon} (N^2 V^{-2} + T N^4 V^{-6})$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1, (1.1))][guth2024largevalues], which attributes the bound with the term $T N^4 V^{-6}$ to
the Montgomery–Halász–Huxley large values estimate. -/
@[expose] public def HuxleyBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (b : ℕ → ℂ) (V T : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → 0 < V → (∀ n, ‖b n‖ ≤ 1) →
    (∀ t ∈ W, t ∈ Set.Icc 0 T) → Separated W 1 →
    (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖) →
    (W.card : ℝ) ≤ C * T ^ ε * ((N : ℝ) ^ 2 * V ^ (-2 : ℤ) + T * (N : ℝ) ^ 4 * V ^ (-6 : ℤ))

/-- **Smoothed large values estimate in the middle range.** For every $\varepsilon > 0$ there
is $C$ such that for $\sigma \in [7/10, 8/10]$, $1 \le N \le T$, $1$-bounded $a_n$ and every
$1$-separated finite set $W$ contained in an interval of length $T$ on which the smoothed
polynomial satisfies $|D_N(t)| \ge N^{\sigma}$,
$|W| \le C T^{\varepsilon} (N^{18/5 - 4\sigma} + T N^{12/5 - 4\sigma})$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§3, proof of Theorem 1.1)][guth2024largevalues]. -/
@[expose] public def SmoothedBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (a : ℕ → ℂ) (σ T₀ T : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → σ ∈ Set.Icc (7 / 10 : ℝ) (8 / 10) → (∀ n, ‖a n‖ ≤ 1) →
    (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    (∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖smoothedPoly N a t‖) →
    (W.card : ℝ) ≤ C * T ^ ε *
      ((N : ℝ) ^ ((18 : ℝ) / 5 - 4 * σ) + T * (N : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ))

/-- **Key proposition of Guth–Maynard.** For all $\varepsilon, \delta > 0$ there is $C$ such
that for natural $N \ge 1$, $\sigma \in [7/10, 8/10]$, $1$-bounded $a_n$ and every finite set
$W$ contained in an interval of length $N^{6/5}$ that is $N^{6\varepsilon/5}$-separated and
on which $|D_N(t)| \ge N^{\sigma}$, $|W| \le C N^{6/5} N^{(12 - 20\sigma)/5 + \delta}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 3.1)][guth2024largevalues]. -/
@[expose] public def KeyPropBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (a : ℕ → ℂ) (σ T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → σ ∈ Set.Icc (7 / 10 : ℝ) (8 / 10) → (∀ n, ‖a n‖ ≤ 1) →
    (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + (N : ℝ) ^ ((6 : ℝ) / 5))) →
    Separated W ((N : ℝ) ^ (6 * ε / 5)) →
    (∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖smoothedPoly N a t‖) →
    (W.card : ℝ) ≤ C * (N : ℝ) ^ ((6 : ℝ) / 5) * (N : ℝ) ^ ((12 - 20 * σ) / 5 + δ)

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
