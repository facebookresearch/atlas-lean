# Smirnov's separation events and color-switching identity

Use critical site percolation on the triangular lattice of mesh $\delta$ in a bounded Jordan domain $D$ with three distinct counterclockwise boundary markings $a_1,a_\tau,a_{\tau^2}$, where $\tau=e^{2\pi i/3}$. Take marked discrete Jordan domains made of hexagons, each of whose markings is a vertex of the dual hexagonal lattice $\delta H$ incident to a unique hexagon inside the discrete domain, and whose three boundary arcs converge uniformly as curves up to increasing reparameterization. Write $(uv)$ for the counterclockwise boundary arc from $u$ to $v$. Define $Q^\delta_\beta(z)$ to be the event that an open simple path from $(a_\beta a_{\tau\beta})$ to $(a_{\tau^2\beta}a_\beta)$ separates $z$ from the opposite arc $(a_{\tau\beta}a_{\tau^2\beta})$, using the corresponding arcs in the discrete domain. The observable is $H^\delta_\beta(z)=\Pr(Q^\delta_\beta(z))$.

For a lattice triangle center $z$ and a displacement $\eta$ to a neighboring triangle center, set

$$
P^\delta_\beta(z,\eta)=\Pr\bigl(Q^\delta_\beta(z+\eta)\setminus Q^\delta_\beta(z)\bigr).
$$

When $z$ and all three of its neighboring triangle centers are in the discrete domain, the directed probabilities satisfy

$$
P^\delta_\beta(z,\eta)=P^\delta_{\tau\beta}(z,\tau\eta).
$$

The identity rotates the index together with the step direction. The ordinary difference $H^\delta_\beta(z+\eta)-H^\delta_\beta(z)$ is $P^\delta_\beta(z,\eta)-P^\delta_\beta(z+\eta,-\eta)$, not a single directed probability.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, Definitions 3.1–3.4 and equation (3.1), pp. 170–173, and Proposition 3.8 and equation (3.4), p. 175, for the domains, separation events, and cyclic identity.
- S. Smirnov, [*Critical percolation in the plane: I. Conformal invariance and Cardy's formula; II. Continuum scaling limit*](https://arxiv.org/abs/0909.4499v1), author preprint dated November 15, 2001, §2 (separation events), equations (3)–(4) and Lemma 2.1.
