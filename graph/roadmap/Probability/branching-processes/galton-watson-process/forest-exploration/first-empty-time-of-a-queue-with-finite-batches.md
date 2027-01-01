# First empty time of a queue with finite batches

Start with a finite list $Q_0$ of length $k$ and prescribe $n$ finite batches $B_0,\ldots,B_{n-1}$ over the same set. The integers $k,n$ may be zero. Entries may repeat and batches may be empty. At step $i+1$ remove the head, then append $B_i$ in order at the back. An empty queue stops the process: the step fails, its batch is not appended and there is no next queue state.

Put $x_i=|B_i|$. Define the integer totals from the input lists, whether or not all steps can be executed:

$$
S_h=k+\sum_{0\le i < h}(x_i-1)\qquad(0\le h\le n).
$$

For each $0\le j\le n$, the first $j$ steps succeed if and only if $S_h>0$ for every $0\le h < j$. This is the [first-passage condition](../../total-progeny-and-the-hitting-time-theorem/is-first-passage.md) on the prefix of length $j$ with starting value $k$.

The queue first empties at time $j$ if and only if this condition holds and $S_j=0$. Time $j$ refers to the queue after $j$ successful removals and appends. At time zero the condition on earlier totals is vacuous, so the empty prefix always succeeds and the first empty time is zero exactly when $k=0$. No empty time within the prescribed batches is required to exist.

## Depends on

- [First passage of the exploration walk](../../total-progeny-and-the-hitting-time-theorem/is-first-passage.md)

## Proof depends on

- [Queue conservation along successful removals](queue-conservation-along-successful-removals.md)

## Sources

The main result is derived here. The running-total identity used in the conservation lemma is background only.

- [The Mathlib Community, *Mathlib* v4.36.0, Finset.sum_range_induction, the additive form of Finset.prod_range_induction, lines 646–658][mathlib-v4-36-0].

[mathlib-v4-36-0]: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L646-L658
