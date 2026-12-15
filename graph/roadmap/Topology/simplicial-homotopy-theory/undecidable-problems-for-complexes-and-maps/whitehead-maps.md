# Whitehead maps and their integer multiples

Let $l>1$ be an integer, let $D^l$ be the $l$-disk, and let $\lambda,\mu:S^l\to S^l\vee S^l$ be the inclusions into the first and second sphere. For each integer $a$, let $\widehat a:S^l\to S^l$ be an effectively constructible PL map of degree $a$ fixing the wedge point, represented by a simplicial map between subdivisions of the sphere as a [finite simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md).

Use the decomposition

$$
S^{2l-1}=\partial(D^l\times D^l)
=(S^{l-1}\times D^l)\cup_{S^{l-1}\times S^{l-1}}(D^l\times S^{l-1}).
$$

Let $c:D^l\to S^l$ contract the [boundary](../../topological-spaces/open-and-closed-sets/boundary-of-subset.md) to the wedge point, and let $\operatorname{pr}_1,\operatorname{pr}_2$ be the projections of $D^l\times D^l$ onto its two factors. The Whitehead map $w:S^{2l-1}\to S^l\vee S^l$ is defined by $\lambda\circ c\circ\operatorname{pr}_2$ on $S^{l-1}\times D^l$ and $\mu\circ c\circ\operatorname{pr}_1$ on $D^l\times S^{l-1}$.

Define $W_2(a):S^{2l-1}\to S^l\vee S^l$ by the same construction with $\lambda$ replaced by $\lambda\circ\widehat a$. Define

$$
W(a)=(\operatorname{id}\vee\operatorname{id})\circ W_2(a):S^{2l-1}\to S^l.
$$

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Boundary of a subset](../../topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

- [Effective degree and homotopy classification for sphere maps](sphere-degree-theorem.md)

## Expansion

- Prove that the degree representatives $\widehat a$ can be chosen to fix the point to which $c$ contracts the boundary (not covered in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).
- Prove that the boundary-gluing construction of $w$ admits an effectively constructible PL realization (stated without proof in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).
- Prove that replacing $\lambda$ by $\lambda\circ\widehat a$ in the boundary-gluing construction admits an effectively constructible PL realization of $W_2(a)$ (stated without proof in Skopenkov, 2023, Section 2, Construction of $W_2(a)$).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), read as [arXiv:2008.00492v2](https://arxiv.org/abs/2008.00492v2): Section 2, Construction of $W_2(a)$; Section 1, Theorem 1.6(a) for $W(a)$.
