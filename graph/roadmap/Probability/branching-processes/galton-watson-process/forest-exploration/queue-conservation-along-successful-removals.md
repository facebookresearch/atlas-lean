# Queue conservation along successful removals

Let $Q_0$ be a finite list of length $k$ and let $B_0,\ldots,B_{n-1}$ be finite lists over the same set, where $k,n\ge 0$ are integers. Lists may be empty and entries may repeat. Write $|L|$ for length and $L\Vert L'$ for concatenation in that order.

At step $i+1$, for $0\le i < n$, remove the head of the current queue and then append the batch $B_i$ at the back. If the queue is empty, the step fails and the process stops without appending $B_i$. A prefix of length $j$ is executable if the first $j$ steps all succeed. Only then write $R_j$ for the list of removed entries in removal order and $Q_j$ for the remaining queue after the appends.

For every executable prefix of length $0\le j\le n$,

$$
R_j\Vert Q_j=Q_0\Vert B_0\Vert\cdots\Vert B_{j-1},
\qquad
|Q_j|=k+\sum_{0\le i < j}(|B_i|-1).
$$

The first equality is an equality of lists, including all repetitions. The second uses integer arithmetic. At $j=0$ the prefix is executable, $R_0$ is empty, the concatenation on the right is $Q_0$ and the sum is zero.

## Depends on

None.

## Proof depends on

- [A finite sum from its running totals](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/a-finite-sum-from-its-running-totals.md)

## Sources

The main result is derived here. The reference is for the running-total identity only.

- [The Mathlib Community, *Mathlib* v4.36.0, Finset.sum_range_induction, the additive form of Finset.prod_range_induction, lines 646–658][mathlib-v4-36-0].

[mathlib-v4-36-0]: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L646-L658
