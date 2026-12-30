# The hybrid logic of transitive frames with a universal second box

Fix a universe of types from which the sets of worlds are taken. The logic $\mathbf{K}_{\mathcal{H}_2} \oplus 45$ is the set of the [$\mathcal{H}_2$-formulas](hybrid-formulas-with-two-boxes.md) that are true at every world of every model on every frame $(W, R, S)$ with $W$ a nonempty type in the universe, $R$ transitive and $S = W \times W$. The definition has one version for each universe.

Here a model is a [hybrid model](hybrid-models-with-two-relations.md) on a frame $(W, R, S)$ for the variables $p_0, p_1, \dots$ and the nominals $n_0, n_1, \dots$, and truth of an [$\mathcal{H}_2$-formula](hybrid-formulas-with-two-boxes.md) at a world $x$ is defined by: $x \models p_i$ iff $x \in \mathfrak{V}(p_i)$; $x \models n_i$ iff $\{x\} = \mathfrak{V}(n_i)$; $x \models \Box\psi$ iff $\psi$ is true at every $y$ with $x R y$; $x \models \Box_h\psi$ iff $\psi$ is true at every $y$ with $x S y$; $\bot$ is true nowhere, and $\psi \to \chi$ is true at $x$ iff $\psi$ is not true at $x$ or $\chi$ is. Since $S = W \times W$, the operator $\Box_h$ quantifies here [over all worlds](satisfies-box-h-iff-of-total.md).

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>, Section 4, pp. 11–12 (definition of $\mathbf{K}_{\mathcal{H}_2} \oplus 45$).
