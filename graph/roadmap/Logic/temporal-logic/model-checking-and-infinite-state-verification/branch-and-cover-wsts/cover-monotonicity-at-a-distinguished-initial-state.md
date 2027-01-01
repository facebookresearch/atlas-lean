# Cover monotonicity at a distinguished initial state

Let $X$ be the state space of an ordered labelled transition system with labels in $\Sigma$, quasi-order $\le$ and distinguished initial state $x_0$. Write $x\to x'$ for a transition with any label and $\to^*$ for a finite sequence of transitions, possibly empty. Assume that each state has only finitely many successors and that $\le$ is a well-quasi-order: every infinite sequence of states has two terms $x_i\le x_j$ with $i < j$.

The *cover* of $x_0$ consists of the states coverable from $x_0$:

$$
\mathrm{Cover}(x_0)=\{y\in X : \exists z\in X,\ x_0\to^*z\text{ and }y\le z\}.
$$

The system is a *cover-WSTS* if it satisfies *cover monotonicity*: for all $x,x',y\in X$,

$$
y\in\mathrm{Cover}(x_0),\quad x\le y,\quad x\to x'
\quad\Longrightarrow\quad
\exists y'\in X,\ y\to^* y'\text{ and }x'\le y'.
$$

Only a state $y$ in the cover must match the step. The matching path need not use the label of the step.

## Depends on

- [Ordered labelled transition systems with an initial state](branch-wsts.md)
- [Well-quasi-orders on states](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md)
- [Finite branching](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/finitely-branching.md)
- [Coverability from a state](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/can-cover.md)

## Proof depends on

None.

## Sources

- [B. Bollig, A. Finkel and A. Suresh, *Branch-well-structured transition systems and extensions*, Logical Methods in Computer Science 20(2), paper 12 (2024), arXiv:2211.15913v4, Definitions 5.3, 5.6 and 5.8][bollig2024branch] (not read; unverified).

[bollig2024branch]: https://arxiv.org/abs/2211.15913v4
