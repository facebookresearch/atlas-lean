# Boolean-valued functions computed by multi-tape Turing machines in time and space

Let $\Sigma$ be a finite alphabet with $\{\mathsf{true}, \mathsf{false}\} \subseteq \Sigma$, let $f : \Sigma^* \to \{\mathsf{true}, \mathsf{false}\}$ and let $T, S : \mathbb{N} \to \mathbb{N}$. The function $f$ is **computable by a Turing machine in time $T$ and space $S$** if there are a number $k \in \mathbb{N}$, a finite set of states, a finite tape alphabet containing $\Sigma$ and a deterministic Turing machine $M$ with a read-only input tape, $k$ work tapes and a write-only output tape such that for every $x \in \Sigma^*$:

1. started with $x$ on its input tape, $M$ halts with the one-letter word $f(x)$ on its output tape;
2. $M$ is [time bounded](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md) by $T$ on $x$: every computation path of $M$ on $x$ with at least $T(|x|)$ steps ends in a halted configuration;
3. $M$ is [space bounded](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md) by $S$ on $x$: every computation path of $M$ on $x$ visits at most $S(|x|)$ work-tape cells, counting the cells visited on each work tape and summing over the work tapes.

The input and output tapes do not count toward space, and a cell counts once however often it is visited.

## Depends on

- [Time-bounded multi-tape machine](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machine](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)

## Proof depends on

Definition only; no proof prerequisites.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Theorem 1.2, where $f : \Sigma^* \to \{\mathsf{true}, \mathsf{false}\}$ is computable by a Turing machine in time $T$ and space $S$, and Section 4, which constructs the simulating machines (Theorem 2 and Section 4 of arXiv:1902.07515v1).
- CSLib at commit `22b39634cb3dc80d829683ad1f65c5680b722309`, `Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean` (`MultiTapeTM`, `Computes`, `ComputesInTimeAndSpace`, `ComputesFunInTimeAndSpace`) and `Cslib/Computability/Machines/Turing/MultiTape/Space.lean` (`RunsInSpace`): the deterministic multi-tape model with a read-only input tape, work tapes and an output tape, its time bound on computation paths and its space measure counting visited work-tape cells.
