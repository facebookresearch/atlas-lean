# Quotient by a compact normal subgroup

Let $G$ be a locally compact Hausdorff group with a countable basis of open sets and a [Haar measure](is-haar-measure.md) $dg$. If $H$ is a compact normal subgroup and $dh$ is the Haar measure of $H$ with total mass $1$, then the image of $dg$ under $G \to G/H$ is a Haar measure on the locally compact group $G/H$, and

$$
\int_G f(g)\, dg = \int_{G/H} f(gH)\, d(gH)
$$

for every integrable function $f$ invariant under $H$. In particular this holds for a compact centre $Z$ and the function $\lvert \langle \pi(g)v, w \rangle \rvert^2$ of a representation with a unitary central character. For a noncompact centre, square-integrability over $G/Z$ is not square-integrability over $G$.

## Depends on

- [Haar measure](is-haar-measure.md), for Haar measures
- [Invariant measure on the quotient and the quotient integral formula](invariant-measure-on-the-quotient-and-the-quotient-integral-formula.md), for the quotient measure

## Proof depends on

- [Invariant measure on the quotient and the quotient integral formula](invariant-measure-on-the-quotient-and-the-quotient-integral-formula.md), for the integration formula on $H\backslash G = G/H$

## Expansion

This node needs a source for its implication. The route it records: the modular function of $G$ is trivial on the compact subgroup $H$ and so is that of $H$ (Garrett, [4.0.4]), so the [quotient integral formula](invariant-measure-on-the-quotient-and-the-quotient-integral-formula.md) applies; for $f$ invariant under $H$ the inner integral over a coset is $f(g)$ times the total mass $1$ of $dh$, and the invariant measure on $G/H$ so normalized is a Haar measure of the group $G/H$. A good expansion cites a settled source for this case (and for its extension from $C_c(G)$ to integrable functions) with locators.

## Sources

- P. Garrett, "Unitary representations of topological groups", notes, 3 August 2014, <https://www-users.cse.umn.edu/~garrett/m/repns/notes_2014-15/06a_unitary_of_top.pdf>: §4, Proposition [4.0.4] (the modular function is trivial on compact subgroups) and Theorem [4.0.6], p. 8.
- J. Bernstein and B. Krötz, "Smooth Fréchet globalizations of Harish-Chandra modules", Israel J. Math. 199 (2014), 45–111, arXiv:0812.1684 (version 3): §10.2, equation (10.1) (square-integrability and the formal degree over $G/Z$ for the quotient measure).
