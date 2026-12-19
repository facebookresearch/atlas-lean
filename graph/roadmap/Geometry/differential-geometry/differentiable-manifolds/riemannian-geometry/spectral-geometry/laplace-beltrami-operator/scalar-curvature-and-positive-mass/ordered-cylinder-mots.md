# Ordered stable MOTS spanning a cylinder

Use the [horizontal barrier hypotheses](horizontal-mots-barriers.md) and
fix $\Lambda$ large enough for the signs there at every height parameter
at least $\Lambda$. Write $x=(x',x^n)$ in the end chart. Let $C_\rho$
consist of the compact core and the points of the end with $|x'|<\rho$;
$C_{\rho,s}$ cuts this region off at $x^n=\pm s$. Write
$\Gamma_{\rho,h}=\{|x'|=\rho,\ x^n=h\}$.

For each sufficiently large $\rho$ one can choose a family
$(\Sigma_{\rho,h})_{-\Lambda\le h\le\Lambda}$ of stable $C^{3,\alpha}$
MOTS in the slab $C_{\rho,\Lambda}$ with boundary $\Gamma_{\rho,h}$ on
the cylinder, meeting it transversely. They are oriented out of the
regions below them, and ordered as boundaries: for $h_1<h_2$ the first
lies strictly below the second.

Each is a $\lambda$-minimizing boundary in $V=C_{\rho,2\Lambda}$, with
$\lambda$ depending only on $\|k\|_{C^0}$. That is, for its boundary
current $T$ and every integral $n$-current $A$ supported in $V$,

$$
\mathbf M_V(T)\le \mathbf M_V(T+\partial A)+\lambda\mathbf M_V(A),
$$

where $\mathbf M_V$ denotes mass in $V$. The prescribed rim is on the
wall, not in this open comparison region.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [Harmonic asymptotics of the metric and momentum tensor](harmonic-asymptotics-momentum-tensor.md)
- [ADM energy and momentum (sphere fluxes)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Outer expansion and stability of marginally outer trapped hypersurfaces](mots-stability-operator.md)
- [Horizontal barriers for the outer expansion](horizontal-mots-barriers.md)

## Proof depends on

- [The Jang equation and its capillarity term](jang-operator.md)

## Expansion

Separate the Plateau construction with prescribed rim from the choice of
ordered regions by nested epigraphs of regularized Jang solutions. Treat
stability, boundary regularity and transversality separately. Use the
horizontal barriers and the comparison principle to confine the result
to the smaller slab (Lemma 6). No differentiability in $h$ is required.

## Sources

- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, Definition 6, p. 10; §§3.1–3.2, notation, Lemma 6 and proof including Figure 1, pp. 11–14.
