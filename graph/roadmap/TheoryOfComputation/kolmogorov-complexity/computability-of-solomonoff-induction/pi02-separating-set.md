# A second-level arithmetical set that is not limit computable

There is a set $A\subseteq\mathbb N$ in $\Pi^0_2$ but not in $\Delta^0_2$.
In particular, one can choose a computable relation $S$ on triples of natural
numbers for which

$$
n\in A \quad\Longleftrightarrow\quad \forall k\in\mathbb N\;\exists i\in\mathbb N\;S(n,k,i).
$$

The distinction is at the **same** level: $\Delta^0_2$ is the intersection of
$\Sigma^0_2$ and $\Pi^0_2$, not the preceding level of the hierarchy.

## Depends on

- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Delta_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-delta.md)

## Proof depends on

- [The strictness of the arithmetical hierarchy](../../degrees-and-hierarchies/hierarchy-strict.md) (the diagonal set at level two in its proof).

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), §2.1 (proper inclusions) and proof of Theorem 4, Eq. (5) (the choice of $A$ and $S$).
