# Smirnov's conformally invariant crossing limit

Let $(D;a,b,c,d)$ be a bounded Jordan domain with four distinct counterclockwise boundary markings. Use marked discrete Jordan domains made of hexagons, each of whose markings is a vertex of the dual hexagonal lattice $\delta H$ incident to a unique hexagon inside the discrete domain, with each marked boundary arc converging uniformly as a curve up to increasing reparameterization to its corresponding arc of $D$. For critical Bernoulli($1/2$) site percolation on the triangular lattice of mesh $\delta$, let $\mathrm{Cross}_\delta(ab,cd)$ be the event of an open path between the two indicated opposite discrete boundary arcs. Then

$$
\lim_{\delta\downarrow0}\Pr\bigl(\mathrm{Cross}_\delta(ab,cd)\bigr)
=\mathcal C(D;a,b,c,d),
$$

where $\mathcal C$ is [Cardy's conformal crossing functional](cardy-carleson-conformal-crossing-formula.md). In Carleson's normalization $\Phi(a)=A$, $\Phi(b)=B$, $\Phi(c)=C$ on a unit-side equilateral triangle, the value is $|\Phi(d)-C|$. Thus the limit is invariant under conformal maps preserving the marked quad.

The separation observable is defined with three markings. The crossing probability is obtained from a boundary value at the fourth marking, rather than a fourth interior observable. With the triple $(a,b,c)$ the relevant component is the one indexed by $a$: its boundary value on the arc from $c$ to $a$, evaluated at $d$, is the value of the affine coordinate that is zero at $C$ and one at $A$.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Cardy's conformal crossing formula in Carleson's coordinates](cardy-carleson-conformal-crossing-formula.md)

## Proof depends on

- [Smirnov's harmonic limits in equilateral-triangle coordinates](smirnov-harmonic-triangle-limit.md)

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, Definitions 3.2–3.4 and Theorem 3.5, pp. 171–172, equation (3.1) and the following boundary evaluation, p. 173, and Carleson's form of Cardy's formula, p. 178.
- S. Smirnov, [*Critical percolation in the plane*](https://arxiv.org/abs/0909.4499v1), author preprint dated November 15, 2001, §2, Theorem 1 and Corollaries 1–3, for the observable limit, boundary crossing identification and equilateral-triangle form.
- S. Smirnov, *Critical percolation in the plane: conformal invariance, Cardy's formula, scaling limits*, C. R. Acad. Sci. Paris Sér. I Math. 333 (2001), 239–244, [DOI](https://doi.org/10.1016/S0764-4442(01)01991-7).
- V. Beffara, *Cardy's formula on the triangular lattice, the easy way*, Fields Inst. Commun. 50, AMS (2007), 39–45.
