/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Reduction
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistribution
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ApproxFunctionalEquation
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.CubicMainTerms
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.EnergyGcd
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.EnergyGcdAux
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.EnergyMoments
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMoments
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrown
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssembly
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxEnergy
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.RefinedThreeTail
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ThreeTailExpansion
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.TwoTail

/-!
# The key proposition of Guth and Maynard

This file composes the proved steps of the argument of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
into the results of the paper that combine several of them: the bound for $S_2$
(Proposition 6.1, from Heath-Brown's estimate on difference sets and the approximate functional
equation), the refined bound for $S_3$ (Proposition 10.1, from the expansion of $S_3$, the
moments of $R$ and equidistribution over affine transformations), the discrete moments of $R$
(Lemmas 11.5 and 11.6), the large gcd terms (Lemma 11.9), the bound for the energy
(Proposition 11.1), the bound for $S_3$ on large value sets (Proposition 11.2), the key
proposition (Proposition 3.1) and the smoothed large values estimate in the middle range. With
the mean value theorem, the Montgomery–Halász–Huxley estimate and the reduction of Section 3
they give the large values estimate (Theorem 1.1), which is proved in the module stating it.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

/-- **Bound for $S_2$.** For every $\varepsilon > 0$, every natural $k \ge 1$ and every
$\eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$ and every finite set $W$
contained in an interval of length $T$ and $T^{\varepsilon}$-separated,
$$|S_2| \le C T^{\eta} \bigl(N^2 |W|^2 + T N |W|^{2 - 1/k}
+ N^2 |W|^{2 - 3/(4k)} T^{1/(2k)}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 6.1)][guth2024largevalues]. -/
public theorem twoTailBound : TwoTailBound :=
  twoTailBound_of_approxFunctionalEquation_of_heathBrownBound approxFunctionalEquation
    heathBrownBound

/-- **Refined bound for $S_3$.** For all $\varepsilon, \eta > 0$ there is $C$ such that for
natural $N \ge 1$, real $T$ with $T^{3/4} \le N \le T$ and every finite set $W$ contained in an
interval of length $T$ and $T^{\varepsilon}$-separated,
$|S_3| \le C T^{\eta} \bigl(T^2 |W|^{3/2} + T N |W|^{1/2} E(W)^{1/2}\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 10.1)][guth2024largevalues]. -/
public theorem refinedThreeTailBound : RefinedThreeTailBound :=
  refinedThreeTailBound_of_expansion_of_moments threeTailExpansionBound expSumL2Bound
    expSumL4Bound smoothedExpSumFourierDecay affineEquidistribution

/-- **Discrete second moment of $R$.** For every $\eta > 0$ there is $C$ such that for natural
$M \ge 1$, real $T \ge 1$ and every $1$-separated finite set $W$ contained in an interval of
length $T$,
$\sum_{M \le n_1, n_2 \le 2M} |R_W(n_1/n_2)|^2
\le C T^{\eta} \bigl(|W|^2 M + |W| M^2 + |W|^{5/4} T^{1/2} M\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.5)][guth2024largevalues]. -/
public theorem discreteSecondMomentBound : DiscreteSecondMomentBound :=
  discreteSecondMomentBound_of_heathBrown heathBrownBound

/-- **Discrete fourth moment of $R$.** For every $\eta > 0$ there is $C$ such that for natural
$M \ge 1$, real $T \ge M$ and every $1$-separated finite set $W$ contained in an interval of
length $T$,
$\sum_{M \le n_1, n_2 \le 2M} |R_W(n_1/n_2)|^4
\le C T^{\eta} \bigl(|W|^4 M + M^2 E(W) + E(W)^{3/4} |W| T^{1/2} M\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.6)][guth2024largevalues]. -/
public theorem discreteFourthMomentBound : DiscreteFourthMomentBound :=
  discreteFourthMomentBound_of_discreteSecondMomentBound discreteSecondMomentBound

/-- **Large gcd terms.** For every $\eta > 0$ there is $C$ such that for natural $N \ge 1$ and
real $T$ with $T^{3/4} \le N \le T$, and every $1$-separated finite set $W$ contained in an
interval of length $T$,
$$\sum_{N \le n_1, n_2 \le 2N,\ \gcd(n_1, n_2) \ge N^2/T} |R_W(n_1/n_2)|^3
\le C T^{\eta} \bigl(N |W|^3 + N T^{1/4} |W|^{21/8} + E(W)^{1/2} |W|^{1/2} N^2\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.9)][guth2024largevalues]. -/
public theorem largeGcdBound : LargeGcdBound :=
  largeGcdBound_of_discreteMomentBounds discreteSecondMomentBound discreteFourthMomentBound

/-- **Bound for the energy.** For every $\eta > 0$ there is $C$ such that for natural $N \ge 1$
and real $T$ with $T^{3/4} \le N \le T$, coefficients $|b_n| \le 1$, real $\sigma$, and every
$1$-separated finite set $W$ contained in an interval of length $T$ on which
$|\sum_{N \le n \le 2N} b_n n^{it}| \ge N^{\sigma}$,
$$E(W) \le C T^{\eta} \bigl(|W| N^{4 - 4\sigma} + |W|^{21/8} T^{1/4} N^{1 - 2\sigma}
+ |W|^3 N^{1 - 2\sigma}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 11.1)][guth2024largevalues]. -/
public theorem energyBound : EnergyBound :=
  energyBound_of_gcdBounds energyCubicMomentBound smallGcdBound largeGcdBound

/-- **Bound for $S_3$ on large value sets.** For all $\varepsilon, \eta > 0$ there is $C$ such
that for natural $N \ge 1$ and real $T$ with $T^{3/4} \le N \le T$, coefficients $|a_n| \le 1$,
real $\sigma$, and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated on which the smoothed polynomial satisfies $|D_N(t)| \ge N^{\sigma}$,
$$|S_3| \le C T^{\eta} \bigl(T^2 |W|^{3/2} + T |W| N^{3 - 2\sigma}
+ T |W|^2 N^{3/2 - \sigma} + T^{9/8} |W|^{29/16} N^{3/2 - \sigma}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 11.2)][guth2024largevalues]. -/
public theorem threeTailBound : ThreeTailBound :=
  threeTailBound_of_refined_of_energy refinedThreeTailBound energyBound

/-- **Key proposition of Guth and Maynard.** For all $\varepsilon, \delta > 0$ there is $C$
such that for natural $N \ge 1$, $\sigma \in [7/10, 8/10]$, $1$-bounded coefficients and every
finite set $W$ contained in an interval of length $N^{6/5}$, $N^{6\varepsilon/5}$-separated, on
which the smoothed Dirichlet polynomial has absolute value at least $N^{\sigma}$,
$|W| \le C N^{6/5} N^{(12 - 20\sigma)/5 + \delta}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 3.1)][guth2024largevalues]. -/
public theorem keyPropBound : KeyPropBound :=
  keyPropBound_of_threeTailBound cubicMainTermBound oneTailBound twoTailBound threeTailBound

/-- **Smoothed large values estimate in the middle range.** For every $\varepsilon > 0$ there
is $C$ such that for $\sigma \in [7/10, 8/10]$, $1 \le N \le T$, coefficients $|a_n| \le 1$ and
every $1$-separated finite set $W$ contained in an interval of length $T$ on which the smoothed
polynomial satisfies $|D_N(t)| \ge N^{\sigma}$,
$|W| \le C T^{\varepsilon} (N^{18/5 - 4\sigma} + T N^{12/5 - 4\sigma})$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§3, proof of Theorem 1.1)][guth2024largevalues]. -/
public theorem smoothedBound : SmoothedBound :=
  smoothedBound_of_keyPropBound keyPropBound

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
