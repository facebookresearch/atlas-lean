# Evaluation of the theta spin network

**Theorem.** In the binor normalization, where a closed loop counts $-2$, the theta spin network with admissible edge labels $a = m + p$, $b = m + n$, $c = n + p$ evaluates to $(-1)^{m+n+p}\, (m+n+p+1)!\, m!\, n!\, p! \,/\, \big((m+n)!\, (n+p)!\, (m+p)!\big)$.

Setting. Spin networks are evaluated in Penrose's binor calculus, which is the Temperley–Lieb (Kauffman bracket) calculus at $A = -1$: a closed unknotted strand evaluates to $\delta = -2$, a crossing is resolved as in the bracket at $A = -1$, and an edge labelled by a nonnegative integer $a$ (twice a spin) stands for $a$ parallel strands carrying the symmetrizer (the Jones–Wenzl idempotent at $A = -1$). A trivalent vertex with labels $(a, b, c)$ is admissible when $a + b + c$ is even and the triangle inequalities hold, equivalently when $m = (a + b - c)/2$, $n = (b + c - a)/2$, $p = (a + c - b)/2$ are nonnegative integers. Then:

1. a closed loop labelled $a$ evaluates to $\Delta_a = (-1)^a (a + 1)$;
2. the theta network $\theta(a, b, c)$, two admissible vertices joined by three edges labelled $a$, $b$, $c$, evaluates to

$$
\theta(a, b, c) = (-1)^{m+n+p} \frac{(m+n+p+1)!\; m!\; n!\; p!}{(m+n)!\; (n+p)!\; (m+p)!} .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. A good expansion adds pages for the binor (Temperley–Lieb at $A = -1$) evaluation of planar diagrams, the Jones–Wenzl idempotents with their recursion and the loop values $\Delta_a$, admissible trivalent vertices, and the theta evaluation as a consequence of the recursion; the classical case can also be checked against $SU(2)$ recoupling, where $|\theta(a, b, c)|$ is a normalization of the Clebsch–Gordan coupling.

Both formulas are the specialization of the Kauffman–Lins evaluations in Temperley–Lieb recoupling theory, where every quantum integer $[k]$ becomes $k$ at $A = -1$. Checks: $\theta(a, a, 0) = \Delta_a$, for instance $\theta(1, 1, 0) = -2$ and $\theta(2, 2, 0) = 3$, while $\theta(2, 2, 2) = -3$. The absolute values are the $SU(2)$ recoupling data: $|\Delta_a| = a + 1$ is the dimension of the spin-$a/2$ representation. Penrose built his spin networks and the spin-geometry theorem, which recovers angles of three-dimensional space from large-spin limits of such evaluations, on these quantities; loop quantum gravity uses the same recoupling theory for its spin-network states ([area spectrum](loop-quantum-gravity-area-spectrum.md)). The underlying skein relation is the spinor form of the [trace identity](sl2-trace-identity.md).

## Sources

- L. H. Kauffman and S. L. Lins, *Temperley-Lieb Recoupling Theory and Invariants of 3-Manifolds*, Annals of Mathematics Studies 134, Princeton University Press, 1994. https://doi.org/10.1515/9781400882533
- S. A. Major, "A spin network primer", American Journal of Physics 67 (1999), 972–980; arXiv:gr-qc/9905020v2, Appendix A, eq. (16) (the theta evaluation) and the loop value $\Delta_n = (-1)^n (n+1)$. https://doi.org/10.1119/1.19175
