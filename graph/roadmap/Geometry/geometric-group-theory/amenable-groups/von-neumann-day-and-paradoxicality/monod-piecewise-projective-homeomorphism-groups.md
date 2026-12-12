# Monod's groups of piecewise projective homeomorphisms

For any subring `$A \le \mathbb{R}$`, Monod's group `$H(A)$` consists of all orientation-preserving homeomorphisms of `$\mathbb{R}$` that are piecewise fractional linear transformations in `$\mathrm{PSL}_2(A)$` with finitely many breakpoints in the set of hyperbolic fixed points of `$\mathrm{PSL}_2(A)$`, subject to the infinity convention below.

**Definition (Monod, 2013).** Let `$\mathrm{PSL}_2(\mathbb{R})$` act on the real projective line `$\mathbb{P}^1(\mathbb{R}) = \mathbb{R} \cup \{\infty\}$` by fractional linear transformations `$t \mapsto (at + b)/(ct + d)$`. For any subring `$A \le \mathbb{R}$` (with `$1 \in A$`), let `$P_A \subseteq \mathbb{P}^1(\mathbb{R})$` denote the set of fixed points of hyperbolic elements of `$\mathrm{PSL}_2(A)$` (elements with `$|\mathrm{tr}| > 2$`).

The projective line is realized as the projectivization of `$\mathbb{R}^2$` with its quotient topology, identifying `$t$` with `$[t:1]$` and `$\infty$` with `$[1:0]$`. Fractional linear transformations use the homogeneous-coordinate action `$[x:y]\mapsto[ax+by:cx+dy]$`, including at poles. Pieces and the hyperbolicity condition are expressed using determinant-one matrix representatives over `$A$`, with coefficients included in `$\mathbb{R}$`. Positive cyclic order is defined by `$\det(v_x,v_y)\det(v_y,v_z)\det(v_z,v_x)>0$` for nonzero homogeneous representatives; orientation-preserving projective homeomorphisms preserve this order.

1. The group `$G(A)$` is the group of all homeomorphisms `$g \in \mathrm{Homeo}^+(\mathbb{P}^1(\mathbb{R}))$` for which there exists a finite partition of `$\mathbb{P}^1(\mathbb{R})$` into intervals with endpoints in `$P_A$` such that on each interval `$g$` coincides with an element of `$\mathrm{PSL}_2(A)$`. The partition is represented by finitely many nondegenerate closed positively oriented arcs covering the projective line, with pairwise disjoint open interiors; a single global projective transformation is also allowed.
2. **Monod's group** `$H(A)$` is the point stabilizer of `$\infty$` in `$G(A)$`,

$$
H(A) = \{g \in G(A) \mid g(\infty) = \infty\} \le \mathrm{Homeo}^+(\mathbb{R}),
$$

identified with a subgroup of real-line homeomorphisms by restriction, and consisting of orientation-preserving piecewise `$\mathrm{PSL}_2(A)$` homeomorphisms of `$\mathbb{R}$` with finitely many breakpoints in `$P_A \cap \mathbb{R}$`, subject to the infinity convention. On the real line, orientation preservation means strict monotonicity. The pieces are the intervals complementary to a finite set of permitted real breakpoints; agreement at their endpoints follows by continuity.

The infinity convention is that, whenever `$\infty\notin P_A$`, there must exist one element of `$\mathrm{PSL}_2(A)$` and `$R>0$` whose projective action agrees with the homeomorphism for every real `$t$` with `$|t|>R$`, on both tails. When `$\infty\in P_A$`, no such shared-tail condition is imposed. One writes `$H = H(\mathbb{R})$` for the ambient group of all piecewise `$\mathrm{PSL}_2(\mathbb{R})$` homeomorphisms of `$\mathbb{R}$`.

## Expansion

Statement prerequisites:

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Sources

- Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad. Sci. USA 110 (2013), no. 12, 4524–4527, [DOI 10.1073/pnas.1218426110](https://doi.org/10.1073/pnas.1218426110); [arXiv:1209.5229v2](https://arxiv.org/abs/1209.5229v2), Section "Construction".
