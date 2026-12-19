# The Boolean hardness reduction for recursive Büchi games

The lower-bound target in Theorem 6 of Hutagalung, Hundeshagen, Kuske, Lange and Lozes is hardness **under computable many-one reductions** for $B\Sigma^1_1$, the class of finite Boolean combinations of lightface $\Sigma^1_1$ sets. For each set $A\subseteq\mathbb N$ in this class, the required reduction is a total computable function taking $x$ to a valid recursive Büchi game presentation in which player 0 wins from the designated vertex exactly when $x\in A$. Injectivity is not required.

## Reduction to account for

The tree test takes a finite list of pairs $(S_i,T_i)$ of nonempty recursive trees. Every tree must contain the empty sequence as its root, whether or not it has an infinite branch: the two component games start at those roots. The test asks whether **some** $S_i$ has an infinite branch while the **corresponding** $T_i$ has none. The proposed product moves along one edge of each tree game at once and marks a pair of vertices only when both coordinates are marked. The last step adds a new start vertex at which player 0 chooses one of the pairs.

A full account needs the reduction from each fixed Boolean combination to this rooted-tree test, and an effective construction for the conjunction within one pair. For the product construction this means specifying its legal initial position, who controls each move, and why the joint Büchi condition accepts exactly the intended plays under the two players' strategies. The final choice between components is a separate step.

## Depends on

- [The recursive Büchi winner problem](recursive-buchi-winner.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Hardness of the infinite-branch test on nonempty trees](infinite-branch-hardness.md)
- [The game for the existence of a branch](positive-tree-game.md)
- [The game for the absence of a branch](negative-tree-game.md)
- [Choice of a component at the start](choice-of-component.md)

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, Theorem 6 and its reduction on pp. 218–219 ([arXiv:1609.04098v1](https://arxiv.org/abs/1609.04098v1)).
