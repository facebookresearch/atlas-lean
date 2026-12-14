# Lodha–Moore orbits contain comparison subgroup orbits on irrational points

Let $G_0=\langle a,b,c\rangle$ be the [Lodha–Moore group of piecewise projective homeomorphisms](lodha-moore-piecewise-projective-group.md), acting on $\mathbb{R}$, and let $K$ be [the projective subgroup used in the Lodha–Moore orbit comparison](lodha-moore-comparison-subgroup.md), acting on $\mathbb{P}^1(\mathbb{R})$. Put $X=\mathbb{R}\setminus\mathbb{Q}$ and define the restrictions of the two orbit equivalence relations to $X$ by

$$
E_{G_0}=\{(r,s) \in X^2 : s=g(r) \text{ for some } g \in G_0\},
$$

$$
E_K=\{(r,s) \in X^2 : s=k(r) \text{ for some } k \in K\}.
$$

**Lemma.** We have $E_K \subseteq E_{G_0}$. Equivalently, for every $r,s \in \mathbb{R}\setminus\mathbb{Q}$, if $s=k(r)$ for some $k \in K$, then $s=g(r)$ for some $g \in G_0$.

## Depends on

- [The real projective line](real-projective-line.md)
- [Projective action of SL₂(A) on the real projective line](projective-map.md)
- [Lodha-Moore group of piecewise projective homeomorphisms](lodha-moore-piecewise-projective-group.md)
- [The projective subgroup used in the Lodha–Moore orbit comparison](lodha-moore-comparison-subgroup.md)

## Proof depends on

- [Lodha-Moore group of piecewise projective homeomorphisms](lodha-moore-piecewise-projective-group.md)
- Lodha–Moore, Section 2: the agreement of $bca^{-1}c^{-1}a$ with $t \mapsto 2t$ on $[0,1]$, and the integer-translation step.
- Lodha–Moore, Section 2: the agreements of $aba$ and $ba^{-3}$ with $t \mapsto -1/t$ on $[-1,-1/2]$ and $[1/2,1]$, respectively, and the scaling step on irrational points.

## Expansion

This page becomes ready once these computations, which Lodha–Moore, Section 2, state as verifiable without giving them, are on pages with proofs:

- $bca^{-1}c^{-1}a$ agrees with $t \mapsto 2t$ on $[0,1]$;
- $aba$ agrees with $t \mapsto -1/t$ on $[-1,-1/2]$, and $ba^{-3}$ agrees with $t \mapsto -1/t$ on $[1/2,1]$.

## Sources

- Yash Lodha and Justin Tatch Moore, *A nonamenable finitely presented group of piecewise projective homeomorphisms*, Groups, Geometry, and Dynamics **10** (2016), no. 1, 177–200, [DOI 10.4171/GGD/347](https://doi.org/10.4171/GGD/347); [arXiv:1308.4250v3](https://arxiv.org/abs/1308.4250v3), Section 2, orbit-comparison argument after Theorem 2.2.
