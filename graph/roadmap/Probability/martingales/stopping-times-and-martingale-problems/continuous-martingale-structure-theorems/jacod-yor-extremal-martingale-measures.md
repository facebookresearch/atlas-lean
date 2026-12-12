# Jacod-Yor theorem on extremal martingale measures

A local martingale measure is extremal among all such measures exactly when the augmented time-zero sigma-field is trivial and every local martingale is, up to its initial value, a stochastic integral against the given process.

**Theorem (Jacod–Yor).** Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0})$ be a filtered measurable space with $\mathcal F=\mathcal F_\infty=\bigvee_t\mathcal F_t$, and let $X=(X^1,\dots,X^d)$ be a continuous $(\mathcal F_t)$-adapted process. Let $\mathcal M(X)$ be the convex set of probability measures $\Pr$ on $\mathcal F$ under which each $X^i$ is a continuous local martingale with respect to the $\Pr$-usual augmentation $(\mathcal F^{\Pr}_t)_{t\ge0}$ of $(\mathcal F_t)$ (the right-continuous filtration $\mathcal F^{\Pr}_t=\bigcap_{s>t}\sigma(\mathcal F_s,\mathcal N^{\Pr})$, where $\mathcal N^{\Pr}$ is the class of $\Pr$-null sets of the $\Pr$-completion of $\mathcal F$). For $\Pr\in\mathcal M(X)$ the following are equivalent:

1. $\Pr$ is an extreme point of $\mathcal M(X)$;
2. the augmented initial $\sigma$-field $\mathcal F^{\Pr}_0$ is $\Pr$-trivial, and every $(\mathcal F^{\Pr}_t,\Pr)$-local martingale $M$ can be written as $M_t=M_0+\sum_{i=1}^d\int_0^tH^i_s\,dX^i_s$ for some $(\mathcal F^{\Pr}_t)$-predictable $H$ that is integrable against $X$ under $\Pr$.

## Expansion

For 1 implies 2: if the augmented initial sigma-field is not trivial, or if some bounded martingale N with N_0 = 0 and |N| <= 1/2 is orthogonal to all stochastic integrals against X, then the measures (1 + N_infinity)P and (1 - N_infinity)P (respectively (1 +- (1_A - P(A)))P for a nontrivial A in the augmented initial sigma-field) belong to M(X), because orthogonality makes N X^i a local martingale, and P is their midpoint. For 2 implies 1: if P = (Q_1 + Q_2)/2 with Q_i in M(X), then Q_1 <= 2P, so its density process Z is a martingale bounded by 2 with Z_0 = 1 by initial triviality; by the representation property Z = 1 + integral of H against X, and since X^i is a Q_1-local martingale, Z X^i is a P-local martingale, which forces the bracket of Z with X^i, hence the bracket of Z, to vanish, so Z = 1 and Q_1 = P. This bracket argument does not need Z to be strictly positive.

## Depends on

- [Local martingales and localization](../../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Martingales and martingale problems are preserved by the usual augmentation](../martingales-and-martingale-problems-are-preserve.md)

## Proof depends on

- [Local martingales and localization](../../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Kunita–Watanabe inequality for continuous local martingales](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/kunita-watanabe-inequality.md)
- [Doléans–Dade stochastic exponential of a continuous local martingale](../../../stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/doleans-dade-stochastic-exponential.md)

## Sources

- J. Jacod and M. Yor, Etude des solutions extremales et representation integrale des solutions pour certains problemes de martingales, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 38 (1977), 83-125, <https://doi.org/10.1007/BF00533303>.
- D. Revuz and M. Yor, Continuous Martingales and Brownian Motion, 3rd ed., Springer (1999), Chapter V, Section 4, <https://doi.org/10.1007/978-3-662-06400-9>.
