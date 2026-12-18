# Gisin and Popescu–Rohrlich: every pure entangled state violates a Bell inequality

Gisin showed, and Popescu and Rohrlich proved in full generality, that every pure entangled bipartite state violates the CHSH inequality for suitable local projective measurements, so for pure states entanglement and Bell nonlocality coincide.

**Theorem (Gisin, 1991; Popescu–Rohrlich, 1992).** Let $|\psi\rangle \in \mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ be a pure state that is not a product state. Then there are binary projective observables $A_0, A_1$ on $\mathbb{C}^{d_A}$ and $B_0, B_1$ on $\mathbb{C}^{d_B}$, with eigenvalues in $\{\pm 1\}$, such that

$$
\bigl|\langle \psi | A_0 \otimes B_0 + A_0 \otimes B_1 + A_1 \otimes B_0 - A_1 \otimes B_1 | \psi\rangle\bigr| > 2.
$$

For a two-qubit state with Schmidt coefficients $\cos\theta, \sin\theta$, $0 < \theta \le \pi/4$, the maximal value of the CHSH expression is $2\sqrt{1 + \sin^2(2\theta)}$.

## Expansion

Writing $|\psi\rangle$ in Schmidt form $\sum_i \lambda_i |ii\rangle$ with at least two nonzero coefficients, one restricts attention to the two-dimensional subspaces spanned by the first two Schmidt vectors on each side, choosing observables that act as qubit spin observables there and as $\pm 1$ elsewhere. For two-qubit states with Schmidt angle $\theta$, optimizing the CHSH value over spin directions gives $2\sqrt{1 + \sin^2 2\theta} > 2$ for $\theta > 0$ (Gisin, and the Horodecki formula), and the restriction argument transfers the violation to arbitrary dimension (Popescu–Rohrlich).

Key unstated prerequisites needed before this node is ready for formalization:

- The Schmidt decomposition and Schmidt rank.
- The CHSH inequality and the classical bound $2$.
- Optimization of the CHSH expression for two-qubit pure states.

## Depends on

- [Classical CHSH bound](chsh-le-three.md)
- [Schmidt decomposition](../schmidt-decomposition.md)

## Proof depends on

- [Classical CHSH bound](chsh-le-three.md)
- [Schmidt decomposition](../schmidt-decomposition.md)

## Sources

- N. Gisin, “Bell's inequality holds for all non-product states”, *Physics Letters A* 154(5-6) (1991), 201–202, [doi:10.1016/0375-9601(91)90805-I](https://doi.org/10.1016/0375-9601(91)90805-I) (main results of both papers).
- S. Popescu and D. Rohrlich, “Generic quantum nonlocality”, *Physics Letters A* 166(5-6) (1992), 293–297, [doi:10.1016/0375-9601(92)90711-T](https://doi.org/10.1016/0375-9601(92)90711-T).
