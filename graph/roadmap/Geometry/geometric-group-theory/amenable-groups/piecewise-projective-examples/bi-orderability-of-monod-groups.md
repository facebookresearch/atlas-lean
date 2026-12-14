# Bi-orderability of Monod's group H

**Proposition.** Let $H := H(\mathbb{R})$ be Monod's ambient group. The group $H$ is bi-orderable: it admits a total order $\le$ such that, for all $a,b,x,y \in H$,

$$
x \le y \quad\Longrightarrow\quad axb \le ayb.
$$

Every subgroup of $H$ is also bi-orderable.

## Depends on

- [Monod's groups of piecewise projective homeomorphisms](monod-piecewise-projective-homeomorphism-groups.md)
- [The ambient group of Monod's groups](ambient-h.md)
- [Orderable groups](../../../../GroupTheory/orderable-groups/README.md)

## Proof depends on

- [The real projective line](real-projective-line.md)
- [The point at infinity of the real projective line](infinity.md)
- [Piecewise projective homeomorphisms of the real line](real-piecewise.md)
- [Orientation-preserving homeomorphisms of the real projective line](preserves-orientation.md)
- Monod, Proof of Proposition 6, after choosing an orientation of the complement of $\infty$, defines positive right germs: “define a (right) germ at a point $p$ to be positive if either its first derivative is~$>1$ or if it is~$=1$ but the second derivative is~$>0$.”
- Monod, Proof of Proposition 6, defines the positive elements: “Then define the set $H_+$ of positive elements of $H$ to consist of all transformations whose first non-trivial germ (starting from $\infty$ along the orientation) is positive.”
- Monod, Proof of Proposition 6: the conjugacy-invariant sub-semigroup and the partition of the non-identity elements that define a bi-invariant total order.

## Expansion

Open: proofs that the set $H_+$ of positive elements is a conjugacy-invariant sub-semigroup with $H\setminus\{e\} = H_+ \sqcup H_+^{-1}$, that every non-identity element of $H$ has a first non-trivial germ, which uses that it has finitely many breakpoints; that a projective transformation fixing a point with first derivative $1$ and second derivative $0$ there is the identity, so every non-trivial germ is positive or negative; and that a conjugacy-invariant positive cone with this partition defines a bi-invariant total order.

## Sources

- Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad. Sci. USA 110 (2013), no. 12, 4524–4527, [DOI 10.1073/pnas.1218426110](https://doi.org/10.1073/pnas.1218426110); [arXiv:1209.5229v2](https://arxiv.org/abs/1209.5229v2), Proposition 6 and its proof.
