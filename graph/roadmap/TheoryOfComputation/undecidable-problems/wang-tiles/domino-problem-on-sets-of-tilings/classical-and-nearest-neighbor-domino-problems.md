# The classical and nearest-neighbor domino problems

Let $A$ be a finite alphabet and let $F$ be a finite family of finite patterns on $\mathbb{Z}^2$. Define

$$
X_F=\{x\in A^{\mathbb{Z}^2}:\text{ no translate of a pattern in }F\text{ appears in }x\}.
$$

The *classical domino problem* asks, given $(A,F)$, whether $X_F$ is nonempty. Its *nearest-neighbor restriction* allows
only forbidden patterns supported on two horizontally or vertically adjacent cells.

For $G=\mathbb{Z}^2$, the [domino problem of a finitely generated group](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md) takes the empty subshifts as its yes-instances, so $\mathrm{DP}(\mathbb{Z}^2)$ is the complement of the classical problem as defined here. The nearest-neighbor restriction is equivalent, by a computable recoding, to the existence problem for [valid Wang tilings](../wang-tiles-and-valid-tilings.md).

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Definition 1 and the nearest-neighbor restriction described immediately after Theorem 2, with the numbering of that version.
