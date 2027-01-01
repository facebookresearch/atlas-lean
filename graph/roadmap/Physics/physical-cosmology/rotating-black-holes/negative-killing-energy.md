# Negative Killing energy where the Killing field is spacelike

**Lemma.** In a Lorentzian vector space of signature $(-, +, \dots, +)$, if $\xi$ is spacelike then some future-directed timelike $p$ has $E = -g(p, \xi) < 0$, while if $\xi$ is future-directed timelike then $E > 0$ for every nonzero future-directed causal $p$. This is the kinematic core of the Penrose process.

Setting. $(V, g)$ is a real vector space of dimension $n + 1$ ($n \ge 0$) with a time-oriented Lorentzian inner product of signature $(-, +, \dots, +)$ (Galloway, Penrose and Floyd, and Wald assume $n \ge 1$; the statement for all $n \ge 0$, where clause 1 is vacuous at $n = 0$, is derived here). For $p, \xi \in V$ put $E_\xi(p) = -g(p, \xi)$.

1. If $g(\xi, \xi) > 0$, there is a future-directed timelike $p$ with $E_\xi(p) < 0$.
2. If $\xi$ is future-directed timelike, then $E_\xi(p) > 0$ for every nonzero future-directed causal $p$.
3. If $\xi \neq 0$ is future-directed null, then $E_\xi(p) \ge 0$ for every future-directed causal $p$, with equality for $p \neq 0$ exactly when $p$ is a positive multiple of $\xi$.

## Expansion

For part 1 fix a future-directed unit timelike $u$ and write $\xi = \alpha u + w$ with $w \perp u$; then $g(\xi, \xi) = -\alpha^2 + |w|^2 > 0$ gives $|w| > |\alpha|$. For $t \in (|\alpha|/|w|, 1)$ the vector $p = u + t\, w/|w|$ is future-directed timelike and $g(p, \xi) = -\alpha + t |w| > 0$. Parts 2 and 3 are the reversed Cauchy–Schwarz inequality for causal vectors in the same time cone. In a stationary spacetime with Killing field $\xi$, $E_\xi(p)$ is conserved along geodesics with momentum $p$. In the ergoregion of a Kerr black hole $\xi$ is spacelike, so a particle there can carry negative conserved energy; Penrose's process splits an incoming body so that one fragment falls in with negative energy and the other escapes with more energy than the original. The total extractable energy is bounded by the [irreducible mass](kerr-irreducible-mass.md).

## Sources

- G. J. Galloway, [*Notes on Lorentzian causality*](https://www.math.miami.edu/~galloway/vienna-course-notes.pdf), §1.1, Definition 1.1 (time orientation) and Proposition 1.1, Eq. (1.5): the reverse Schwarz inequality for causal vectors. The equality case for two future null vectors follows in an orthonormal frame from equality in the spatial Cauchy–Schwarz inequality.
- R. Penrose and R. M. Floyd, "Extraction of rotational energy from a black hole", Nature Physical Science 229 (1971), 177–179. https://doi.org/10.1038/physci229177a0
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 12. https://doi.org/10.7208/chicago/9780226870373.001.0001
