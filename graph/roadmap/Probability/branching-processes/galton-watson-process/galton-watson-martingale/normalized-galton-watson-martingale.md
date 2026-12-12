# Normalized Galton–Watson martingale

Let the [labelled Galton–Watson tree](../ulam-harris-labelled-galton-watson-trees-and-pro.md)
start from one root and have offspring law $\nu$ on $\mathbb N$, with
[mean offspring number](../mean.md) $0<m<\infty$. Write $Z_n$ for the size of
generation $n$ and $\mathcal F_n$ for the information in the tree through that
generation. Then $\mathbb E Z_n=m^n$ and $W_n=Z_n/m^n$ is a nonnegative
martingale with respect to $(\mathcal F_n)$. It converges almost surely to a
finite nonnegative limit $W$.

If $q$ is the [extinction probability](../extinction-prob.md), then
$\mathbb P(W=0)\in\{q,1\}$, including the case in which every individual has
exactly one child. The [second-moment result](second-moments-of-the-galton-watson-martingale.md)
gives the variance and $L^2$ limit under the additional supercritical and
finite-variance hypotheses.

## Depends on

- [Labelled Galton–Watson tree and generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Mean offspring number](../mean.md)
- [Extinction probability](../extinction-prob.md)

## Proof depends on

- [Martingale almost-sure convergence](../../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Extinction probability as the least fixed point](../is-least-extinction-prob.md)
- [Galton–Watson extinction criterion](../extinction-prob-eq-one-iff.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, equation (5.1), Propositions 5.4–5.5 and Corollary 5.7 (pp. 134–137); Section 12.2, equation (12.5) and the proof of Lemma 12.2 (pp. 417–418), for the martingale property with respect to $(\mathcal F_n)$.
