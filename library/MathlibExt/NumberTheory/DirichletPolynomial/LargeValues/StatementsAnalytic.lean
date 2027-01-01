/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Defs
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Statements
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytic steps of the Guth–Maynard key proposition

This file states, as propositions, the analytic steps between the Gram kernel and the key
proposition of [Guth and Maynard, *New large value estimates for Dirichlet
polynomials*][guth2024largevalues], so that the assembly of the key proposition can be proved
before the steps themselves. Section and result numbers refer to that paper.

The cubic trace $\sum_{t_1, t_2, t_3 \in W} G_N(t_1 - t_2) G_N(t_2 - t_3) G_N(t_3 - t_1)$ of
the Gram kernel is split, by Poisson summation $G_N = g_0 + g'$ with
$g_0(t) = N \hat h_t(0)$ and $g'(t) = N \sum_{m \ne 0} \hat h_t(mN)$, into four pieces
$S_0, S_1, S_2, S_3$ according to the number of factors $g'$; the pieces $S_1, S_2, S_3$ are
the sums of the same names in the paper.

Each bound written $A \lessapprox B$ in the paper is stated with explicit quantifiers: for
every $\eta > 0$ there is $C$, depending only on $\eta$ and on the fixed exponents named before
it, with $A \le C T^{\eta} B$ uniformly in all other data. Every range hypothesis is explicit.

The steps are:
* the main term and the pieces with one, two and three factors $g'$ (Lemma 4.5,
  Propositions 5.1, 6.1, 7.1, 7.2 and 10.1, Lemmas 8.2–8.4);
* the approximate functional equation (Lemma 6.2) and Heath-Brown's double sum bound
  (Theorem 1.6);
* sums over affine images (Proposition 9.1, Lemma 9.2);
* the energy bounds (Propositions 11.1 and 11.2, Lemmas 11.3–11.9);
* the inputs of the Montgomery–Halász–Huxley estimate: an exponential sum bound and the
  Halász–Montgomery inequality.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified), to which Guth and Maynard credit Theorem 1.6
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform

/-! ### Objects -/

/-- **Main term of the Gram kernel.** For a natural number $N$ and real $t$,
$g_0(t) = N \hat h_t(0)$, the zero frequency of the Poisson summation of the Gram kernel. -/
@[expose] public def gramMain (N : ℕ) (t : ℝ) : ℂ :=
  (N : ℂ) * 𝓕 (hFun t) 0

/-- **Tail of the Gram kernel.** For a natural number $N$ and real $t$,
$g'(t) = N \sum_{m \ne 0} \hat h_t(mN)$, the non-zero frequencies of the Poisson summation of
the Gram kernel; for $N \ge 1$ the series converges absolutely and
$G_N(t) = g_0(t) + g'(t)$. -/
@[expose] public def gramTail (N : ℕ) (t : ℝ) : ℂ :=
  (N : ℂ) * ∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)

/-- **Modulus of the tail of the Gram kernel.** For a natural number $N$ and real $t$,
$|g'(t)| = N \bigl|\sum_{m \ne 0} \hat h_t(mN)\bigr|$. -/
public theorem norm_gramTail (N : ℕ) (t : ℝ) :
    ‖gramTail N t‖ = N * ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ := by
  rw [gramTail, norm_mul, Complex.norm_natCast]

/-- **Cyclic triple sum.** For a finite set $W$ of reals and functions $f, g, h$,
$\sum_{t_1, t_2, t_3 \in W} f(t_1 - t_2)\, g(t_2 - t_3)\, h(t_3 - t_1)$. -/
@[expose] public def tripleSum (W : Finset ℝ) (f g h : ℝ → ℂ) : ℂ :=
  ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, f (t₁ - t₂) * g (t₂ - t₃) * h (t₃ - t₁)

/-- **The piece $S_0$.** The cyclic triple sum of the main term $g_0$ of the Gram kernel over
$W$. -/
@[expose] public def cubicPiece0 (N : ℕ) (W : Finset ℝ) : ℂ :=
  tripleSum W (gramMain N) (gramMain N) (gramMain N)

/-- **The piece $S_1$.** The sum of the three cyclic triple sums over $W$ with exactly one
factor equal to the tail $g'$ of the Gram kernel and two equal to the main term $g_0$; it is
the sum $S_1$ of Guth and Maynard (the terms of the Poisson expansion of the cubic trace with
exactly one non-zero frequency).

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§5)][guth2024largevalues]. -/
@[expose] public def cubicPiece1 (N : ℕ) (W : Finset ℝ) : ℂ :=
  tripleSum W (gramTail N) (gramMain N) (gramMain N) +
    tripleSum W (gramMain N) (gramTail N) (gramMain N) +
    tripleSum W (gramMain N) (gramMain N) (gramTail N)

/-- **The piece $S_2$.** The sum of the three cyclic triple sums over $W$ with exactly two
factors equal to the tail $g'$ of the Gram kernel; it is the sum $S_2$ of Guth and Maynard
(exactly two non-zero frequencies).

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§5)][guth2024largevalues]. -/
@[expose] public def cubicPiece2 (N : ℕ) (W : Finset ℝ) : ℂ :=
  tripleSum W (gramTail N) (gramTail N) (gramMain N) +
    tripleSum W (gramTail N) (gramMain N) (gramTail N) +
    tripleSum W (gramMain N) (gramTail N) (gramTail N)

/-- **The piece $S_3$.** The cyclic triple sum of the tail $g'$ of the Gram kernel over $W$;
it is the sum $S_3$ of Guth and Maynard (all three frequencies non-zero).

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§5)][guth2024largevalues]. -/
@[expose] public def cubicPiece3 (N : ℕ) (W : Finset ℝ) : ℂ :=
  tripleSum W (gramTail N) (gramTail N) (gramTail N)

/-- **The terms $I_m$.** For a natural number $N$, a finite set $W$ of reals and integers
$m_1, m_2, m_3$,
$I_m = N^3 \sum_{t_1, t_2, t_3 \in W} \hat h_{t_1 - t_2}(m_1 N)\, \hat h_{t_2 - t_3}(m_2 N)\,
\hat h_{t_3 - t_1}(m_3 N)$. -/
@[expose] public def cubicFourierTerm (N : ℕ) (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) : ℂ :=
  (N : ℂ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
    𝓕 (hFun (t₁ - t₂)) (m₁ * N) * 𝓕 (hFun (t₂ - t₃)) (m₂ * N) * 𝓕 (hFun (t₃ - t₁)) (m₃ * N)

/-- **Symmetric bump.** The smooth function $x \mapsto \psi(2 - |x|)$, where $\psi$ is the
standard smooth transition function; it takes values in $[0, 1]$, equals $1$ for $|x| \le 1$
and vanishes for $|x| \ge 2$. -/
@[expose] public def symBump (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - |x|)

/-- **Bump on a positive interval.** For $0 < a \le b$, the smooth function
$x \mapsto \psi(2x/a - 1)\, \psi(2 - x/b)$, where $\psi$ is the standard smooth transition
function; it takes values in $[0, 1]$, equals $1$ on $[a, b]$ and vanishes outside
$(a/2, 2b)$. -/
@[expose] public def radialBump (a b x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / a - 1) * Real.smoothTransition (2 - x / b)

/-- **Smoothed exponential sum $\tilde R$.** For a finite set $W$ of reals, a width $H > 0$, a
scale $B > 0$ and real $u$,
$\tilde R(u) = \bigl(\int B\, \tilde\psi_1(B(u - v))\, \tilde\psi_2(v)\, |R_W(v)|^2 \, dv
\bigr)^{1/2}$, where $\tilde\psi_1(x) = \beta(x / H)$ for the symmetric bump $\beta$ and
$\tilde\psi_2$ is the bump equal to $1$ on $[1/4, 4]$ and vanishing outside $(1/8, 8)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§7, (7.5), with the scale $NM$ written $B$)][guth2024largevalues]. -/
@[expose] public def smoothedExpSum (W : Finset ℝ) (H B u : ℝ) : ℝ :=
  Real.sqrt (∫ v, B * symBump (B * (u - v) / H) * radialBump (1 / 4) 4 v * ‖expSum W v‖ ^ 2)

/-- **The integrals $\tilde I_m$.** For a finite set $W$ of reals, a width $H$, a scale $B$
and integers $m_1, m_2, m_3$, the integral over $v \in [1/2, 2]$ of
$|R_W(v)|\, \tilde R\bigl(\frac{m_1 v + m_3}{m_2 v}\bigr)\,
\tilde R\bigl(\frac{m_1 v + m_3}{m_2}\bigr)$, where $\tilde R$ is the smoothed exponential sum
of width $H$ and scale $B$. -/
@[expose] public def smoothedTripleIntegral (W : Finset ℝ) (H B : ℝ) (m₁ m₂ m₃ : ℤ) : ℝ :=
  ∫ v in (1 / 2 : ℝ)..2, ‖expSum W v‖ * smoothedExpSum W H B ((m₁ * v + m₃) / (m₂ * v)) *
    smoothedExpSum W H B ((m₁ * v + m₃) / m₂)

/-- **Integers in an annulus.** For reals $a, b$, the finite set of integers $m$ with
$a \le |m| \le b$. -/
@[expose] public def intAnnulus (a b : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈b⌉) ⌈b⌉).filter fun m => a ≤ |(m : ℝ)| ∧ |(m : ℝ)| ≤ b

/-- **Sums of affine images.** For a function $f$ and natural numbers $M_1, M_2, M_3$, the
integral over $u \in \mathbb{R}$ of
$\bigl(\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)\bigr)^2$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§9, the integrals defining $J(f)$)][guth2024largevalues]. -/
@[expose] public def affineIntegral (f : ℝ → ℝ) (M₁ M₂ M₃ : ℕ) : ℝ :=
  ∫ u, (∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
    ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₃ ∈ Finset.Icc (-(M₃ : ℤ)) M₃,
      f ((m₁ * u + m₃) / m₂)) ^ 2

/-- **Smoothing at scale $1/T$.** For a function $f$ and reals $T, \delta$,
$\tilde f(u) = T \int \beta\bigl(T(u - v)/T^{\delta}\bigr) f(v)\, dv$, where $\beta$ is the
symmetric bump. -/
@[expose] public def scaleSmoothing (f : ℝ → ℝ) (T δ u : ℝ) : ℝ :=
  T * ∫ v, symBump (T * (u - v) / T ^ δ) * f v

/-- **Smoothly weighted exponential sum.** For reals $X$ and $\tau$,
$\sum_{n} w(n/X)\, n^{i\tau}$, the sum running over the integers $n \in [X, 2X]$ (outside of
which the weight vanishes). -/
@[expose] public def weightedExpSum (X τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, (weight ((n : ℝ) / X) : ℂ) * (n : ℂ) ^ (I * τ)

/-! ### The cubic trace: main term and the pieces $S_1$ and $S_2$ -/

/-- **Main term of the cubic trace.** For every $\varepsilon > 0$
there is $C$ such that for natural $N \ge 1$ and $T \ge N$, and every finite set $W$ contained
in an interval of length $T$ and $T^{\varepsilon}$-separated,
$|S_0 - |W|\, g_0(0)^3| \le C T^{-100}$: in the cyclic triple sum of $g_0$ only the diagonal
$t_1 = t_2 = t_3$ contributes.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 4.5)][guth2024largevalues]. -/
@[expose] public def CubicMainTermBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
    ‖cubicPiece0 N W - (W.card : ℂ) * gramMain N 0 ^ 3‖ ≤ C * T ^ (-100 : ℝ)

/-- **Fourier expansion of $S_3$.** For natural $N \ge 1$ and every
finite set $W$ of reals, the terms $I_m$ with $m \in (\mathbb{Z} \setminus \{0\})^3$ are
absolutely summable and $S_3 = \sum_{m_1, m_2, m_3 \ne 0} I_m$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 4.5)][guth2024largevalues]. -/
@[expose] public def CubicTailExpansion : Prop :=
  ∀ (N : ℕ) (W : Finset ℝ), 1 ≤ N →
    Summable (fun m : {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} =>
      ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖) ∧
    cubicPiece3 N W =
      ∑' m : {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0},
        cubicFourierTerm N W m.1 m.2.1 m.2.2

/-- **The piece $S_1$ is negligible.** For every
$\varepsilon > 0$ there is $C$ such that for natural $N \ge 1$ and real $T$ with
$T^{3/4} \le N \le T$, and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated, $|S_1| \le C T^{-10}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 5.1)][guth2024largevalues]. -/
@[expose] public def OneTailBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → T ^ ((3 : ℝ) / 4) ≤ N → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) →
    Separated W (T ^ ε) →
    ‖cubicPiece1 N W‖ ≤ C * T ^ (-10 : ℝ)

/-- **Approximate functional equation.** We state Lemma 6.2 of Guth and Maynard in the
following form, with a real scale $X$ in place of $N$, a cutoff $M$ chosen freely with
$T^{\eta} |t| / X \le M \le T^2$, and the error term inside the integral. For all
$\varepsilon, \eta > 0$ there is $C$ such that for reals $X, T, t, M$ with $1 \le X \le T$,
$T^{\varepsilon} \le |t| \le T$ and $T^{\eta} |t| / X \le M \le T^2$,
$$\Bigl|\sum_{m \ne 0} \hat h_t(mX)\Bigr| \le C |t|^{-1/2}
\int_{-T^{\eta}}^{T^{\eta}} \Bigl(\Bigl|\sum_{1 \le m \le M} m^{-i(t + u)}\Bigr|
+ C T^{-100}\Bigr) \, du:$$
the tail of the Poisson summation of $\sum_n h_t(n/X)$ is controlled by Dirichlet polynomials of
length about $|t|/X$. The cutoff $M$ is free so that it can be fixed on a dyadic range of $|t|$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 6.2)][guth2024largevalues]. -/
@[expose] public def ApproxFunctionalEquation : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (X T t M : ℝ),
    1 ≤ X → X ≤ T → T ^ ε ≤ |t| → |t| ≤ T → T ^ η * |t| / X ≤ M → M ≤ T ^ 2 →
    ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * X)‖ ≤
      C * |t| ^ (-(1 : ℝ) / 2) * ∫ u in (-T ^ η)..(T ^ η),
        ‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ +
      C * T ^ (-100 : ℝ)

/-- **Heath-Brown's double sum bound.** For every $\eta > 0$ there is $C$ such that for natural
$N \ge 1$, real $T \ge 1$, complex coefficients $a_n$ with $|a_n| \le A$, and every
$1$-separated finite set $\mathcal T$ contained in an interval of length $T$,
$$\sum_{t_1, t_2 \in \mathcal T} \Bigl|\sum_{N \le n \le 2N} a_n n^{i(t_1 - t_2)}\Bigr|^2
\le C T^{\eta} A^2 \bigl(|\mathcal T|^2 N + |\mathcal T| N^2
+ |\mathcal T|^{5/4} T^{1/2} N\bigr).$$
The coefficient bound $A$ is arbitrary, so the statement applies to the divisor-bounded
coefficients of powers of Dirichlet polynomials and to unimodular coefficients.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Theorem 1.6)][guth2024largevalues], who credit it to [Heath-Brown, *A large values
estimate for Dirichlet polynomials*][heathbrown1979largevalues] (not read; unverified). -/
@[expose] public def HeathBrownBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (a : ℕ → ℂ) (A T T₀ : ℝ) (𝒯 : Finset ℝ),
    1 ≤ N → 1 ≤ T → (∀ n, ‖a n‖ ≤ A) → (∀ t ∈ 𝒯, t ∈ Set.Icc T₀ (T₀ + T)) →
    Separated 𝒯 1 →
    ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 ≤
      C * T ^ η * A ^ 2 * ((𝒯.card : ℝ) ^ 2 * N + 𝒯.card * (N : ℝ) ^ 2 +
        (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N)

/-- **Bound for $S_2$.** For every $\varepsilon > 0$, every
natural $k \ge 1$ and every $\eta > 0$ there is $C$ such that for natural $N \ge 1$, real
$T \ge N$ and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated,
$$|S_2| \le C T^{\eta} \bigl(N^2 |W|^2 + T N |W|^{2 - 1/k}
+ N^2 |W|^{2 - 3/(4k)} T^{1/(2k)}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 6.1)][guth2024largevalues]. -/
@[expose] public def TwoTailBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ η > (0 : ℝ), ∃ C : ℝ,
    ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
    ‖cubicPiece2 N W‖ ≤ C * T ^ η * ((N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
      T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) +
      (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)))

/-! ### The piece $S_3$ -/

/-- **Cancellation within the integrals $I_m$.** For all
$\varepsilon, \eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$, every
finite set $W$ contained in an interval of length $T$ and $T^{\varepsilon}$-separated, and all
integers $m_1, m_2, m_3$,
$$|I_m| \le C N^3 \int_{1/2}^{2} \int_{1/2}^{2}
\Bigl(\mathbf 1\bigl[|m_1 v_1 + m_2 v_2 + m_3| \le T^{\eta}/N\bigr]\,
|R_W(v_1)|\, |R_W(v_2/v_1)|\, |R_W(v_2)| + C T^{-200}\Bigr) \, dv_2 \, dv_1.$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 7.1)][guth2024largevalues]. -/
@[expose] public def KeyCancellationBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ) (m₁ m₂ m₃ : ℤ),
    1 ≤ N → (N : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
    ‖cubicFourierTerm N W m₁ m₂ m₃‖ ≤
      C * (N : ℝ) ^ 3 * ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |m₁ * v₁ + m₂ * v₂ + m₃| ≤ T ^ η / N then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) +
      C * T ^ (-200 : ℝ)

/-- **Expansion of $S_3$.** We state Proposition 7.2 of Guth and Maynard in the following
form, with the range $M \lessapprox T/N$ of the paper replaced by $MN \le T$. For all
$\varepsilon, \eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T$ with
$T^{3/4} \le N \le T$ and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated, there are natural numbers $1 \le M_1 \le M$ with $MN \le T$ such
that
$$|S_3| \le C T^{\eta} \frac{N^2}{M} \sum_{M_1 \le |m_1| \le 2M_1}\
\sum_{M/8 \le |m_2|, |m_3| \le 8M} \tilde I_m + C T^{-100},$$
where $\tilde I_m$ is built from the smoothed exponential sum $\tilde R$ of width $T^{\eta}$
and scale $MN$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 7.2)][guth2024largevalues]. -/
@[expose] public def ThreeTailExpansionBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → T ^ ((3 : ℝ) / 4) ≤ N → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) →
    Separated W (T ^ ε) →
    ∃ M₁ M : ℕ, 1 ≤ M₁ ∧ M₁ ≤ M ∧ (M : ℝ) * N ≤ T ∧
      ‖cubicPiece3 N W‖ ≤ C * T ^ η * ((N : ℝ) ^ 2 / M) *
        ∑ m₁ ∈ intAnnulus M₁ (2 * M₁), ∑ m₂ ∈ intAnnulus ((M : ℝ) / 8) (8 * M),
          ∑ m₃ ∈ intAnnulus ((M : ℝ) / 8) (8 * M),
            smoothedTripleIntegral W (T ^ η) (M * N) m₁ m₂ m₃ +
        C * T ^ (-100 : ℝ)

/-- **Second moment of $R$.** For every $\varepsilon > 0$ and every
$c \ge 1$ there is $C$ such that for real $T \ge 1$ and every finite set $W$ contained in an
interval of length $T$ and $T^{\varepsilon}$-separated,
$\int_{1/c}^{c} |R_W(v)|^2 \, dv \le C |W|$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.2)][guth2024largevalues]. -/
@[expose] public def ExpSumL2Bound : Prop :=
  ∀ ε > (0 : ℝ), ∀ c ≥ (1 : ℝ), ∃ C : ℝ, ∀ (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
    ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 2 ≤ C * W.card

/-- **Fourth moments of $R$ and $\tilde R$.** For every
$\eta > 0$ and every $c \ge 1$ there is $C$ such that for reals $T, B \ge 1$ and every
$1$-separated finite set $W$ contained in an interval of length $T$,
$\int_{1/c}^{c} |R_W(v)|^4 \, dv \le C T^{\eta} E(W)$ and
$\int_{\mathbb R} \tilde R(u)^4 \, du \le C T^{3\eta} E(W)$, where $\tilde R$ is the smoothed
exponential sum of width $T^{\eta}$ and scale $B$. The proof of this bound does not use the
$1$-separation hypothesis.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.3)][guth2024largevalues]. -/
@[expose] public def ExpSumL4Bound : Prop :=
  ∀ η > (0 : ℝ), ∀ c ≥ (1 : ℝ), ∃ C : ℝ, ∀ (T B T₀ : ℝ) (W : Finset ℝ),
    1 ≤ T → 1 ≤ B → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    (∫ v in c⁻¹..c, ‖expSum W v‖ ^ 4 ≤ C * T ^ η * energy W) ∧
    (∫ u, smoothedExpSum W (T ^ η) B u ^ 4 ≤ C * T ^ (3 * η) * energy W)

/-- **Fourier decay of smoothings of $|R|^2$.** For every $\eta > 0$
and every natural $j$ there is $C$ such that for reals $1 \le B \le T$, every finite set $W$
contained in an interval of length $T$, every upper bound $S$ of the function
$f(u) = \psi(u) \tilde R(u)^2$ (with $\psi$ the bump equal to $1$ on $[1/16, 16]$, which is $1$ on
the support of $\tilde R$ once $T^{\eta}/B$ is small, and $\tilde R$ the smoothed exponential sum
of width $T^{\eta}$ and scale $B$) and every real $\xi$,
$|\xi|^j |\hat f(\xi)| \le C T^{\eta} T^j S$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.4)][guth2024largevalues]. -/
@[expose] public def SmoothedExpSumFourierDecay : Prop :=
  ∀ η > (0 : ℝ), ∀ j : ℕ, ∃ C : ℝ, ∀ (T B T₀ S ξ : ℝ) (W : Finset ℝ),
    1 ≤ T → 1 ≤ B → B ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) →
    (∀ u, radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η) B u ^ 2 ≤ S) →
    |ξ| ^ j * ‖𝓕 (fun u : ℝ =>
      ((radialBump (1 / 16) 16 u * smoothedExpSum W (T ^ η) B u ^ 2 : ℝ) : ℂ)) ξ‖ ≤
      C * T ^ η * T ^ j * S

/-- **Equidistribution over affine transformations.** We state Proposition 9.1 of Guth and
Maynard in the following form, in which the Fourier decay of $f$ is assumed with a single
factor $T^{\theta}$, for one $\theta > 0$ depending on $c$ and $\delta$, rather than with a
factor $T^{\varepsilon}$ for every $\varepsilon > 0$. For
every $c \ge 1$ and $\delta > 0$ there is $\theta > 0$ such that for all constants $A_j$ there
is $C$ with the following property. Let $T \ge 1$, let $M \ge 1$ be natural, and let $f \ge 0$
be continuous, vanishing outside $[1/c, c]$, with maximum $S$ and with
$|\xi|^j |\hat f(\xi)| \le A_j T^{\theta} T^j S$ for all $j$ and $\xi$. Then for all natural
$M_1, M_2, M_3 \le M$,
$$\int \Bigl(\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
f\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr)\Bigr)^2 du
\le C T^{\delta} \Bigl(M^6 \Bigl(\int f\Bigr)^2 + M^4 \int f^2\Bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 9.1)][guth2024largevalues]. -/
@[expose] public def AffineEquidistribution : Prop :=
  ∀ c ≥ (1 : ℝ), ∀ δ > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ A : ℕ → ℝ, ∃ C : ℝ,
    ∀ (T S : ℝ) (M : ℕ) (f : ℝ → ℝ),
    1 ≤ T → 1 ≤ M → Continuous f → (∀ u, 0 ≤ f u) → (∀ u, f u ≠ 0 → u ∈ Set.Icc c⁻¹ c) →
    (∀ u, f u ≤ S) → (∃ u, f u = S) →
    (∀ (j : ℕ) (ξ : ℝ), |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ A j * T ^ θ * T ^ j * S) →
    ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → M₃ ≤ M →
      affineIntegral f M₁ M₂ M₃ ≤
        C * T ^ δ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u, f u ^ 2)

/-- **Iterative bound for sums of affine images.** For every
$c \ge 1$ and $\delta > 0$ there is $\theta > 0$ such that for all constants $A_j$ there is $C$
with the following property. Let $T$, $M$, $f$ and $S$ be as in the equidistribution over
affine transformations, and let $\tilde f(u) = T \int \beta(T(u - v)/T^{\delta}) f(v)\, dv$ be
the smoothing of $f$ at scale $T^{\delta}/T$. If $K \ge 0$ bounds the integrals of squared sums
of affine images of $\tilde f$ for all natural $M_1, M_2 \le M$ and $M_3 \le 8cM$, then for all
natural $M_1, M_2, M_3 \le M$ the corresponding integral for $f$ is at most
$C T^{\delta} \bigl(M^6 (\int f)^2 + (M^4 \int f^2)^{1/2} K^{1/2}\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 9.2)][guth2024largevalues]. -/
@[expose] public def AffineIteration : Prop :=
  ∀ c ≥ (1 : ℝ), ∀ δ > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ A : ℕ → ℝ, ∃ C : ℝ,
    ∀ (T S K : ℝ) (M : ℕ) (f : ℝ → ℝ),
    1 ≤ T → 1 ≤ M → Continuous f → (∀ u, 0 ≤ f u) → (∀ u, f u ≠ 0 → u ∈ Set.Icc c⁻¹ c) →
    (∀ u, f u ≤ S) → (∃ u, f u = S) →
    (∀ (j : ℕ) (ξ : ℝ), |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ A j * T ^ θ * T ^ j * S) →
    0 ≤ K →
    (∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → (M₃ : ℝ) ≤ 8 * c * M →
      affineIntegral (fun u => scaleSmoothing f T δ u) M₁ M₂ M₃ ≤ K) →
    ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → M₃ ≤ M →
      affineIntegral f M₁ M₂ M₃ ≤
        C * T ^ δ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 +
          ((M : ℝ) ^ 4 * ∫ u, f u ^ 2) ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2))

/-- **Refined bound for $S_3$.** For all
$\varepsilon, \eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T$ with
$T^{3/4} \le N \le T$ and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated,
$|S_3| \le C T^{\eta} \bigl(T^2 |W|^{3/2} + T N |W|^{1/2} E(W)^{1/2}\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 10.1)][guth2024largevalues]. -/
@[expose] public def RefinedThreeTailBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → T ^ ((3 : ℝ) / 4) ≤ N → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) →
    Separated W (T ^ ε) →
    ‖cubicPiece3 N W‖ ≤ C * T ^ η * (T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2) +
      T * N * (W.card : ℝ) ^ ((1 : ℝ) / 2) * (energy W : ℝ) ^ ((1 : ℝ) / 2))

/-! ### Additive energy -/

/-- **Bound for the energy.** For every $\eta > 0$ there is
$C$ such that for natural $N \ge 1$ and real $T$ with $T^{3/4} \le N \le T$, $1$-bounded
$b_n$, real $\sigma$, and every $1$-separated finite set $W$ contained in an interval of length
$T$ on which $|\sum_{N \le n \le 2N} b_n n^{it}| \ge N^{\sigma}$,
$$E(W) \le C T^{\eta} \bigl(|W| N^{4 - 4\sigma} + |W|^{21/8} T^{1/4} N^{1 - 2\sigma}
+ |W|^3 N^{1 - 2\sigma}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 11.1)][guth2024largevalues]. -/
@[expose] public def EnergyBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (b : ℕ → ℂ) (σ T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → T ^ ((3 : ℝ) / 4) ≤ N → (N : ℝ) ≤ T → (∀ n, ‖b n‖ ≤ 1) →
    (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    (∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖) →
    (energy W : ℝ) ≤ C * T ^ η * ((W.card : ℝ) * (N : ℝ) ^ (4 - 4 * σ) +
      (W.card : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
      (W.card : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ))

/-- **Bound for $S_3$ on large value sets.** For all
$\varepsilon, \eta > 0$ there is $C$ such that for natural $N \ge 1$ and real $T$ with
$T^{3/4} \le N \le T$, $1$-bounded $a_n$, real $\sigma$, and every finite set $W$ contained in
an interval of length $T$ and $T^{\varepsilon}$-separated on which the smoothed polynomial
satisfies $|D_N(t)| \ge N^{\sigma}$,
$$|S_3| \le C T^{\eta} \bigl(T^2 |W|^{3/2} + T |W| N^{3 - 2\sigma}
+ T |W|^2 N^{3/2 - \sigma} + T^{9/8} |W|^{29/16} N^{3/2 - \sigma}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 11.2)][guth2024largevalues]. -/
@[expose] public def ThreeTailBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C : ℝ,
    ∀ (N : ℕ) (a : ℕ → ℂ) (σ T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → T ^ ((3 : ℝ) / 4) ≤ N → (N : ℝ) ≤ T → (∀ n, ‖a n‖ ≤ 1) →
    (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
    (∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖smoothedPoly N a t‖) →
    ‖cubicPiece3 N W‖ ≤ C * T ^ η * (T ^ 2 * (W.card : ℝ) ^ ((3 : ℝ) / 2) +
      T * W.card * (N : ℝ) ^ (3 - 2 * σ) + T * (W.card : ℝ) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) +
      T ^ ((9 : ℝ) / 8) * (W.card : ℝ) ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ))

/-- **Dirichlet polynomials do not vary too fast.** We state Lemma 11.3 of Guth and Maynard in
the following form, with the error term inside the integral. For every
$\eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$, $1$-bounded $b_n$ and
real $t$, the polynomial $D(u) = \sum_{N \le n \le 2N} b_n n^{iu}$ satisfies
$|D(t)| \le C \int_{t - T^{\eta}}^{t + T^{\eta}} (|D(u)| + C T^{-100}) \, du$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.3)][guth2024largevalues]. -/
@[expose] public def LocalAverageBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (b : ℕ → ℂ) (T t : ℝ),
    1 ≤ N → (N : ℝ) ≤ T → (∀ n, ‖b n‖ ≤ 1) →
    ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖ ≤
      C * ∫ u in (t - T ^ η)..(t + T ^ η),
        ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * u)‖ +
      C * T ^ (-100 : ℝ)

/-- **Energy controlled by a discrete third moment.** For every
$\eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$, $1$-bounded $b_n$,
real $\sigma$, and every $1$-separated finite set $W$ contained in an interval of length $T$
on which $|\sum_{N \le n \le 2N} b_n n^{it}| \ge N^{\sigma}$,
$E(W) \le C T^{\eta} N^{-2\sigma} \sum_{N \le n_1, n_2 \le 2N} |R_W(n_1/n_2)|^3$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.4)][guth2024largevalues]. -/
@[expose] public def EnergyCubicMomentBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (b : ℕ → ℂ) (σ T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → (∀ n, ‖b n‖ ≤ 1) →
    (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    (∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖) →
    (energy W : ℝ) ≤ C * T ^ η * (N : ℝ) ^ (-2 * σ) *
      ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
        ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3

/-- **Discrete second moment of $R$.** For every $\eta > 0$ there is
$C$ such that for natural $M \ge 1$, real $T \ge 1$ and every $1$-separated finite set $W$
contained in an interval of length $T$,
$\sum_{M \le n_1, n_2 \le 2M} |R_W(n_1/n_2)|^2
\le C T^{\eta} \bigl(|W|^2 M + |W| M^2 + |W|^{5/4} T^{1/2} M\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.5)][guth2024largevalues]. -/
@[expose] public def DiscreteSecondMomentBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (M : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ M → 1 ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    ∑ n₁ ∈ Finset.Icc M (2 * M), ∑ n₂ ∈ Finset.Icc M (2 * M), ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 2 ≤
      C * T ^ η * ((W.card : ℝ) ^ 2 * M + W.card * (M : ℝ) ^ 2 +
        (W.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * M)

/-- **Discrete fourth moment of $R$.** For every $\eta > 0$ there is
$C$ such that for natural $M \ge 1$, real $T \ge M$ and every $1$-separated finite set $W$
contained in an interval of length $T$,
$\sum_{M \le n_1, n_2 \le 2M} |R_W(n_1/n_2)|^4
\le C T^{\eta} \bigl(|W|^4 M + M^2 E(W) + E(W)^{3/4} |W| T^{1/2} M\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.6)][guth2024largevalues]. -/
@[expose] public def DiscreteFourthMomentBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (M : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ M → (M : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    ∑ n₁ ∈ Finset.Icc M (2 * M), ∑ n₂ ∈ Finset.Icc M (2 * M), ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 4 ≤
      C * T ^ η * ((W.card : ℝ) ^ 4 * M + (M : ℝ) ^ 2 * energy W +
        (energy W : ℝ) ^ ((3 : ℝ) / 4) * W.card * T ^ ((1 : ℝ) / 2) * M)

/-- **$R$ is locally constant at scale $1/T$.** For every
$\eta > 0$ and every $c \ge 1$ there is $C$ such that for real $T \ge 1$, every $1$-separated
finite set $W$ contained in an interval of length $T$ and every $v \in [1/c, c]$,
$|R_W(v)| \le C T \int_{v - T^{\eta}/T}^{v + T^{\eta}/T} |R_W(v')| \, dv' + C T^{-100}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.7)][guth2024largevalues]. -/
@[expose] public def ExpSumLocalAverageBound : Prop :=
  ∀ η > (0 : ℝ), ∀ c ≥ (1 : ℝ), ∃ C : ℝ, ∀ (T T₀ v : ℝ) (W : Finset ℝ),
    1 ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 → v ∈ Set.Icc c⁻¹ c →
    ‖expSum W v‖ ≤
      C * T * (∫ v' in (v - T ^ η / T)..(v + T ^ η / T), ‖expSum W v'‖) + C * T ^ (-100 : ℝ)

/-- **Small gcd terms.** For every $\eta > 0$ there is $C$ such that
for natural $N \ge 1$, reals $T \ge N$ and $D \ge 1$, and every $1$-separated finite set $W$
contained in an interval of length $T$,
$\sum_{N \le n_1, n_2 \le 2N,\ \gcd(n_1, n_2) \le D} |R_W(n_1/n_2)|^3
\le C T^{\eta} (DT + N^2) |W|^{1/2} E(W)^{1/2}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.8)][guth2024largevalues]. -/
@[expose] public def SmallGcdBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ D : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → 1 ≤ D → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
    ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
      (if (Nat.gcd n₁ n₂ : ℝ) ≤ D then ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 else 0) ≤
      C * T ^ η * (D * T + (N : ℝ) ^ 2) * (W.card : ℝ) ^ ((1 : ℝ) / 2) *
        (energy W : ℝ) ^ ((1 : ℝ) / 2)

/-- **Large gcd terms.** For every $\eta > 0$ there is $C$ such that
for natural $N \ge 1$ and real $T$ with $T^{3/4} \le N \le T$, and every $1$-separated finite
set $W$ contained in an interval of length $T$,
$$\sum_{N \le n_1, n_2 \le 2N,\ \gcd(n_1, n_2) \ge N^2/T} |R_W(n_1/n_2)|^3
\le C T^{\eta} \bigl(N |W|^3 + N T^{1/4} |W|^{21/8} + E(W)^{1/2} |W|^{1/2} N^2\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.9)][guth2024largevalues]. -/
@[expose] public def LargeGcdBound : Prop :=
  ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → T ^ ((3 : ℝ) / 4) ≤ N → (N : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) →
    Separated W 1 →
    ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
      (if (N : ℝ) ^ 2 / T ≤ (Nat.gcd n₁ n₂ : ℝ) then ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 else 0) ≤
      C * T ^ η * ((N : ℝ) * (W.card : ℝ) ^ 3 +
        N * T ^ ((1 : ℝ) / 4) * (W.card : ℝ) ^ ((21 : ℝ) / 8) +
        (energy W : ℝ) ^ ((1 : ℝ) / 2) * (W.card : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2)

/-! ### Inputs of the Montgomery–Halász–Huxley estimate -/

/-- **Smoothly weighted exponential sums.** For every natural $j$ there is $C$ such that for
reals $X \ge 1$ and $\tau$ with $|\tau| \ge 1$,
$\bigl|\sum_n w(n/X)\, n^{i\tau}\bigr| \le C \bigl(|\tau|^{1/2} + X |\tau|^{-j}\bigr)$. -/
@[expose] public def WeightedExpSumBound : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ X τ : ℝ, 1 ≤ X → 1 ≤ |τ| →
    ‖weightedExpSum X τ‖ ≤ C * (|τ| ^ ((1 : ℝ) / 2) + X * |τ| ^ (-(j : ℝ)))

/-- **Halász–Montgomery inequality.** Let $S \subseteq S'$ be finite sets of positive integers,
$b_n$ complex, $\varphi$ real with $\varphi \ge 1$ on $S$ and $\varphi \ge 0$ on $S'$, $W$ a
finite set of reals and $K \ge 0$. If
$\sum_{t' \in W} |\sum_{n \in S'} \varphi(n) n^{i(t' - t)}| \le K$ for every $t \in W$, then
$\sum_{t \in W} |\sum_{n \in S} b_n n^{it}|^2 \le K \sum_{n \in S} |b_n|^2$. -/
@[expose] public def HalaszMontgomeryInequality : Prop :=
  ∀ (S S' : Finset ℕ) (b : ℕ → ℂ) (φ : ℕ → ℝ) (W : Finset ℝ) (K : ℝ),
    S ⊆ S' → (∀ n ∈ S', 0 < n) → (∀ n ∈ S, 1 ≤ φ n) → (∀ n ∈ S', 0 ≤ φ n) → 0 ≤ K →
    (∀ t ∈ W, ∑ t' ∈ W, ‖∑ n ∈ S', (φ n : ℂ) * (n : ℂ) ^ (I * (t' - t))‖ ≤ K) →
    ∑ t ∈ W, ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * t)‖ ^ 2 ≤ K * ∑ n ∈ S, ‖b n‖ ^ 2

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
