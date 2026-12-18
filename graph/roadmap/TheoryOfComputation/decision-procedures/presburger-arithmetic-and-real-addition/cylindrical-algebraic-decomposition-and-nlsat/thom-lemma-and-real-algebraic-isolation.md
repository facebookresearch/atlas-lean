# Thom's lemma and real algebraic root encoding

For any nonconstant univariate polynomial $P \in R[y]$ over a real closed field $R$, the map sending each real root of $P$ to the derivative sign vector of $P'$ at that root (its Thom encoding) is injective, and the Thom order $\prec_P$ determines the real order among roots.

Let $R$ be a real closed field (in particular $R = \mathbb{R}$) and let $P(y) = \sum_{h=0}^p \gamma_h y^h \in R[y]$ with $p \ge 1$ and $\gamma_p \ne 0$. Write $\mathrm{Der}(P) = (P, P', \dots, P^{(p-1)})$ for $P$ and its first $p - 1$ derivatives (extending any sign condition $\eta$ on $\mathrm{Der}(P)$ by $\eta(p) = \mathrm{sgn}(\gamma_p)$). Given a root $\theta \in R$ of $P$, its *Thom encoding* with respect to $P$ is the sign tuple of $\mathrm{Der}(P')$ evaluated at $\theta$.

For two distinct sign conditions $\eta_1, \eta_2$ on $\mathrm{Der}(P)$, let $q$ be the largest index with $\eta_1(q) \ne \eta_2(q)$; define $\eta_1 \prec_P \eta_2$ if either $\eta_1(q) < \eta_2(q)$ and $\eta_1(q+1) = +1$, or $\eta_1(q) > \eta_2(q)$ and $\eta_1(q+1) = -1$.

**Lemma (Thom's Lemma; Perrucci–Roy, Section 2.2 and Proposition 4).**

1. *Injectivity of Thom encodings:* Mapping each real root $\theta \in R$ of $P$ to the sign tuple of $\mathrm{Der}(P')$ evaluated at $\theta$ is injective on the real root set of $P$: distinct roots of $P$ always yield distinct Thom encodings.
2. *Order determination (Perrucci–Roy 2017, Proposition 4):* For any $\theta_1, \theta_2 \in R$, if $\mathrm{sgn}(\mathrm{Der}(P)(\theta_1)) \prec_P \mathrm{sgn}(\mathrm{Der}(P)(\theta_2))$, then $\theta_1 < \theta_2$. In particular, $\prec_P$ totally orders the realizable sign conditions on $\mathrm{Der}(P)$ and determines the order between any two real roots of $P$.

## Depends on

- [Semialgebraic set](../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)

## Proof depends on

- [Semialgebraic set](../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)

## Sources

- D. Perrucci and M.-F. Roy, "Elementary recursive quantifier elimination based on Thom encoding and sign determination", *Annals of Pure and Applied Logic* 168(8):1588–1604, 2017, [doi:10.1016/j.apal.2017.03.001](https://doi.org/10.1016/j.apal.2017.03.001), open copy [https://hal.science/hal-01375410v1/file/1609.02879v2.pdf](https://hal.science/hal-01375410v1/file/1609.02879v2.pdf) (Section 2.2, Definition 2, Notation 3, and Proposition 4: Thom encodings, injectivity on real roots, and order determination).
- M. Coste and M.-F. Roy, "Thom's lemma, the coding of real algebraic numbers and the computation of the topology of semi-algebraic sets", *Journal of Symbolic Computation* 5(1–2):121–129, 1988, [doi:10.1016/S0747-7171(88)80008-7](https://doi.org/10.1016/S0747-7171(88)80008-7) (Proposition 1.1 and Section 2: Thom's lemma and real algebraic encodings).
- S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry* (2nd ed.), Springer, 2006, [doi:10.1007/3-540-33099-2](https://doi.org/10.1007/3-540-33099-2) (Chapter 2, Proposition 2.27: Thom's lemma).
