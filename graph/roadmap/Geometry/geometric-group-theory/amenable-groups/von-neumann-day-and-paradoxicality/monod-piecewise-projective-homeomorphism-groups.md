# Monod's groups of piecewise projective homeomorphisms

For any subring $A \le \mathbb{R}$, Monod's group $H(A)$ consists of all orientation-preserving homeomorphisms of $\mathbb{R}$ that are piecewise fractional linear transformations in $\mathrm{PSL}_2(A)$ with finitely many breakpoints in the set of hyperbolic fixed points of $\mathrm{PSL}_2(A)$.

**Definition (Monod, 2013).** Let $\mathrm{PSL}_2(\mathbb{R})$ act on the real projective line $\mathbb{P}^1(\mathbb{R}) = \mathbb{R} \cup \{\infty\}$ by fractional linear transformations $t \mapsto (at + b)/(ct + d)$. For any subring $A \le \mathbb{R}$ (with $1 \in A$), let $P_A \subseteq \mathbb{P}^1(\mathbb{R})$ denote the set of fixed points of hyperbolic elements of $\mathrm{PSL}_2(A)$ (elements with $|\mathrm{tr}| > 2$).

1. The group $G(A)$ is the group of all homeomorphisms $g \in \mathrm{Homeo}^+(\mathbb{P}^1(\mathbb{R}))$ for which there exists a finite partition of $\mathbb{P}^1(\mathbb{R})$ into intervals with endpoints in $P_A$ such that on each interval $g$ coincides with an element of $\mathrm{PSL}_2(A)$.
2. **Monod's group** $H(A)$ is the point stabilizer of $\infty$ in $G(A)$,

    $$
    H(A) = \{g \in G(A) \mid g(\infty) = \infty\} \le \mathrm{Homeo}^+(\mathbb{R}),
    $$

    consisting of orientation-preserving piecewise $\mathrm{PSL}_2(A)$ homeomorphisms of $\mathbb{R}$ with finitely many breakpoints in $P_A \cap \mathbb{R}$. One writes $H = H(\mathbb{R})$ for the ambient group of all piecewise $\mathrm{PSL}_2(\mathbb{R})$ homeomorphisms of $\mathbb{R}$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

None.

## Sources

- Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad. Sci. USA 110 (2013), no. 12, 4524–4527, [DOI 10.1073/pnas.1218426110](https://doi.org/10.1073/pnas.1218426110); [arXiv:1209.5229v2](https://arxiv.org/abs/1209.5229v2), Section "Construction".
