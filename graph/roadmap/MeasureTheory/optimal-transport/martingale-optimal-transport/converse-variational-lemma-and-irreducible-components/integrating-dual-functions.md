# Integrating dual functions that differ from a convex function by bounded terms

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, concentrated on an interval $I$.

1. For every convex $\chi : I \to \mathbb R$, the quantity $\int \bigl(\int \chi\,d\pi_x - \chi(x)\bigr)\,d\mu(x) \in [0, \infty]$ is the same for all martingale plans $\pi$ from $\mu$ to $\nu$, with disintegrations $(\pi_x)$.
2. For measurable $\varphi, \psi$ and convex $\chi$ on $I$ with $\varphi - \chi$ and $\psi + \chi$ bounded, define

    $$\int \varphi\,d\mu + \int \psi\,d\nu := \int (\varphi - \chi)\,d\mu + \int (\psi + \chi)\,d\nu - \int \Bigl(\int \chi\,d\pi_x - \chi(x)\Bigr)\,d\mu(x) \in [-\infty, \infty[,$$

    which by part 1 does not depend on $\pi$.

3. If moreover $\Delta$ is measurable and $\varphi(x) + \psi(y) + \Delta(x)(y - x) \le c(x, y)$ for all $x, y \in I$, for a continuous cost $c$ satisfying the sufficient integrability condition, then $\int \varphi\,d\mu + \int \psi\,d\nu \le \int c\,d\pi$ for every martingale plan $\pi$; and if equality holds $\pi$-almost surely and $\int c\,d\pi$ is finite, then equality holds in the integrated form.

The page assumes the sufficient integrability condition and, for the equality, that $\int c\,d\pi$ is finite; the source states Corollary A.17 for the continuous cost fixed throughout its Sections A.2 and A.3.

## Depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)
- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [Jensen's inequality](../../../integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Monotone convergence theorem](../../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Proof

*Part 1.* Let $K_n$ be compact intervals increasing to $I$, and $\chi_n$ the smallest convex function on $I$ equal to $\chi$ on $K_n$, affine outside $K_n$ with the one-sided derivatives of $\chi$ at the endpoints. Each $\chi_n$ has linear growth, $\chi_n \uparrow \chi$, and $\chi_m - \chi_n$ is convex for $m \ge n$, since its right derivative is nondecreasing. Let $f(x) = \int \chi\,d\pi_x - \chi(x)$ and $f_n$ likewise. Jensen's inequality for the conditional laws, which have barycenter $x$, gives $0 \le f_n \le f_m$ for $n \le m$, applied to $\chi_n$ and $\chi_m - \chi_n$; and $f_n \to f$ pointwise by monotone convergence in $\int \chi_n\,d\pi_x$ (with $\chi_1$ integrable for $\pi_x$). By monotone convergence

$$\int f\,d\mu = \lim_n \int f_n\,d\mu = \lim_n (\int \chi_n\,d\nu - \int \chi_n\,d\mu),$$

which does not involve $\pi$.

*Part 3.* For $\mu$-almost every $x$, integrate the inequality, written as

$$(\varphi - \chi)(x) + (\psi + \chi)(y) - (\chi(y) - \chi(x)) + \Delta(x)(y - x) \le c(x, y),$$

 against $\pi_x$: the $\Delta$ term integrates to $0$ because $\pi_x$ has barycenter $x$, so

$$(\varphi - \chi)(x) + \int (\psi + \chi)\,d\pi_x - f(x) \le \int c(x, \cdot)\,d\pi_x.$$

The first two terms are bounded and $f \ge 0$; integrating in $\mu$ gives the inequality, with $\int \int (\psi + \chi)\,d\pi_x\,d\mu = \int (\psi + \chi)\,d\nu$. Under equality $\pi$-almost surely, the conditional inequalities are equalities for $\mu$-almost every $x$, all terms are finite after integration because $\int c\,d\pi$ is, and integrating gives equality.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.3, Lemma A.15 and its proof, Definition A.16 and Corollary A.17. This page states Definition A.16 in the form with $\varphi - \chi$ and $\psi + \chi$ bounded.
