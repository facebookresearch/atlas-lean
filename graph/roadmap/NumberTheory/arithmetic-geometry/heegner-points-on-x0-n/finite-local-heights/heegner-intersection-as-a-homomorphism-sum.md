# The Heegner intersection as a sum of homomorphism counts

Take $N,K,D,H,x,\mathcal A,\sigma,m$ as in the [Hecke divisor setup](multiplicity-in-a-hecke-divisor.md),
so $m\ge1$ is prime to $N$. Suppose $r_{\mathcal A}(m)=0$. At any finite place $v\mid p$ of $H$ let $W$ be
the completion of the maximal unramified extension of $\mathcal O_{H_v}$ and $\pi$ a uniformizer.
Write $\underline x,\underline x^\sigma$ for the sections over $W$ of the integral model.
Then

$$
(\underline x\cdot T_m\underline x^\sigma)
=\frac12\sum_{n\ge1}\#\operatorname{Hom}_{W/\pi^n}(\underline x^\sigma,\underline x)_{\deg m}.
$$

Only finitely many summands are nonzero. The degree here belongs to a homomorphism of the two isogeny
diagrams; the count includes both signs.

## Expansion

Separate the reduction injections and intersection of Hom groups in III (4.5) from the calculation of the
intersection. For $p\nmid m$, III (5.1) gives the identity at each $n$ in the notation of the deformation formula:

$$
h_n(\underline x^\sigma,\underline x;m)=\sum_{y\in T_m x^\sigma} h_n(\underline y,\underline x;1).
$$

For $p\mid m$, separate the ordinary case from the inert and ramified lifting calculations in III §6,
keeping the even and odd values of $\operatorname{ord}_p(m)$ distinct.

## Depends on

- [Multiplicity of a Heegner point in a Hecke divisor](multiplicity-in-a-hecke-divisor.md), for the data and the hypothesis on $r_{\mathcal A}$
- [The integral moduli model of $X_0(N)$](integral-moduli-model-of-x0-n.md), for the sections
- [Homomorphisms between cyclic isogeny diagrams](homomorphisms-of-cyclic-isogeny-diagrams.md), for the degree-$m$ sets
- [Néron's local symbol as an intersection of Heegner sections](neron-symbol-as-a-heegner-intersection.md), for the intersection over $W$

## Proof depends on

- [Components of a Hecke divisor over the unramified base](components-of-a-hecke-divisor.md), for the decomposition by level
- [Intersections of sections by deformation of isogenies](intersections-by-deformation-of-isogenies.md), for the degree-one formula

The prime-to-$p$ kernel lifting and the comparison with the level-zero lift modulo the first and second powers
of the uniformizer in the extension of definition are the additional inputs in III §5.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  III §4, Proposition (4.4) and (4.5), p. 258; III §5, (5.1)–(5.4), pp. 258–259; III §6, proof of (4.4)
  following (6.2), pp. 260–261.
