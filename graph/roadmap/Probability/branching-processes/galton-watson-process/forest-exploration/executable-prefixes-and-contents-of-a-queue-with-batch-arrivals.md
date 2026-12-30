# Executable prefixes and contents of a queue with batch arrivals

Let $Q_0$ be a finite list of length $k\ge 0$, and let
$B_0,\ldots,B_{n-1}$ be $n\ge 0$ finite lists of elements of the same
set. Entries may repeat. Write $|L|$ for list length and $L\Vert L'$
for concatenation in the displayed order.

At step $i+1$ remove the head of the current queue, then append $B_i$
at the back. If the queue is empty the step cannot start, and its batch
is not appended. Let $R_j$ be the list of the first $j$ removals in
order and $Q_j$ the queue after those removals and appends, whenever
these $j$ steps can be executed. In particular $R_0$ is empty.

Put $x_i=|B_i|$ and define the integer counts

$$
S_j=k+\sum_{0\le i<j}(x_i-1)\qquad(0\le j\le n).
$$

For every $0\le j\le n$, the first $j$ steps can be executed if and
only if $S_h>0$ for every $0\le h<j$. This is the first-passage
condition on $(x_i)_{0\le i<j}$ with starting value $k$.
For every such executable prefix,

$$
R_j\Vert Q_j=Q_0\Vert B_0\Vert\cdots\Vert B_{j-1},
\qquad |Q_j|=S_j.
$$

In particular the queue first empties at $j$ exactly when $S_j=0$ and
all earlier counts are positive. The empty prefix is always executable;
its right-hand list is $Q_0$, and the first empty time is zero if $k=0$.
No queue state is asserted after a failed step.

## Expansion

The executable-prefix criterion, the ordered list identity and the
first empty time for a finite sequence of batches.

## Depends on

- [First passage of the exploration walk](../../total-progeny-and-the-hitting-time-theorem/is-first-passage.md)

## Proof depends on

- [A finite sum from its running totals](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/a-finite-sum-from-its-running-totals.md)

## Sources

- The queue result is derived here. The running-total identity is
  Mathlib's [`Finset.sum_range_induction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L646-L658).
