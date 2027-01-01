# Evaluation of the theta spin network

**Theorem.** In the binor normalization, where a closed loop counts $-2$, the theta spin network with admissible edge labels $a = m + p$, $b = m + n$, $c = n + p$ evaluates to $(-1)^{m+n+p}\, (m+n+p+1)!\, m!\, n!\, p! \,/\, \big((m+n)!\, (n+p)!\, (m+p)!\big)$.

Setting. Spin networks are evaluated in Penrose's binor calculus, which is the Temperley–Lieb (Kauffman bracket) calculus at $A = -1$: a closed unknotted strand evaluates to $\delta = -2$, a crossing is resolved as in the bracket at $A = -1$, and an edge labelled by a nonnegative integer $a$ (twice a spin) stands for $a$ parallel strands carrying the symmetrizer (the Jones–Wenzl idempotent at $A = -1$). A trivalent vertex with labels $(a, b, c)$ is admissible when $a + b + c$ is even and the triangle inequalities hold, equivalently when $m = (a + b - c)/2$, $n = (b + c - a)/2$, $p = (a + c - b)/2$ are nonnegative integers. Then:

1. a closed loop labelled $a$ evaluates to $\Delta_a = (-1)^a (a + 1)$;
2. the theta network $\theta(a, b, c)$, two admissible vertices joined by three edges labelled $a$, $b$, $c$, evaluates to

$$
\theta(a, b, c) = (-1)^{m+n+p} \frac{(m+n+p+1)!\; m!\; n!\; p!}{(m+n)!\; (n+p)!\; (m+p)!} .
$$

## Depends on


- [Tensor evaluation of open and closed binor diagrams](binor-diagram-evaluation.md)
- [Signed permutation definition of the binor strand symmetrizer](binor-strand-symmetrizer.md)
- [Admissible trivalent vertex in binor calculus](admissible-binor-trivalent-vertex.md)

## Proof depends on


- [Evaluation of a labeled binor loop](binor-labeled-loop-value.md)

## Expansion

Identify the binor tensor rules with the Temperley–Lieb skein calculus at $A=-1$, identify the signed permutation symmetrizer with the Jones–Wenzl idempotent, and establish its recursion. Give a diagrammatic derivation of the labeled-loop recurrence $\Delta_0=1$, $\Delta_1=-2$, and $\Delta_{r+2}=-2\Delta_{r+1}-\Delta_r$ for $r\ge0$, and derive the general theta evaluation from the idempotent recursion. Major’s Appendix A, equation (16), records the theta formula without this derivation.

Explain the specialization of both Kauffman–Lins evaluations, including why the quantum integer $[k]$ becomes $k$ at $A=-1$ in the stated convention. Account for the checks $\theta(a,a,0)=\Delta_a$, $\theta(1,1,0)=-2$, $\theta(2,2,0)=3$, and $\theta(2,2,2)=-3$. Make the $SU(2)$ comparison precise: identify $|\Delta_a|=a+1$ with the dimension of the spin-$a/2$ representation and specify the Clebsch–Gordan normalization encoded by $|\theta(a,b,c)|$.

The large-spin recovery of angles in Penrose’s spin-geometry theorem is a separate step. The [area spectrum](loop-quantum-gravity-area-spectrum.md) is an application of the recoupling calculus, and the [trace identity](sl2-trace-identity.md) is related to the underlying spinor skein relation; neither is a substitute for the recursive theta derivation.

## Sources

- L. H. Kauffman and S. L. Lins, *Temperley-Lieb Recoupling Theory and Invariants of 3-Manifolds*, Annals of Mathematics Studies 134, Princeton University Press, 1994. https://doi.org/10.1515/9781400882533
- S. A. Major, "A spin network primer", American Journal of Physics 67 (1999), 972–980; arXiv:gr-qc/9905020v2, Appendix A, eq. (16) (the theta evaluation) and the loop value $\Delta_n = (-1)^n (n+1)$. https://doi.org/10.1119/1.19175
