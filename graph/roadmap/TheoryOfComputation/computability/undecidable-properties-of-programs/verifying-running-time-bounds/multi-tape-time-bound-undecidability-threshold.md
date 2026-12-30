# Verifying a time bound for multi-tape machines is undecidable exactly when T(n) ≥ n+1

For a function $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$, whether a given multi-tape Turing machine runs in time $T(n)$ is undecidable if $T(n) \ge n + 1$ for every $n$, and decidable otherwise.

**Theorem.** Let $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$. The problem $\mathrm{HALT}_{T(n)}$ of [deciding whether a multi-tape Turing machine runs in time T(n)](turing-machines-running-within-a-time-bound.md) is undecidable if and only if $T(n) \ge n + 1$ for all $n \in \mathbb{N}$.

For example, verifying the time bounds $n + 1$, $n^2 + 1$, or $2^n$ is undecidable, while the bounds $n^3$ (which is $0$ at $n = 0$) and the constant $5$ can be verified. The input of the problem is the machine; $T$ is fixed and need not be computable or monotone.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Time-bounded multi-tape machine](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Decidability by multi-stack machines](../../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](../../../../ComputerScience/machine-learning/transformers-and-language-models/recurrent-language-models/empty-input-halting-in-rnn-reductions.md): halting of a one-tape machine on the empty word is undecidable, hence so is non-halting; a machine step that leaves the head in place is replaced by two moves to fit the one-tape model of this folder.
- [Transfer of multi-stack decidability along many-one reductions](../halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Closure of multi-stack decidability under complement](../../decidable-and-recognizable-predicates/not.md)
- [Verifying a multi-tape time bound below n+1 at some length is decidable](sublinear-threshold-time-bound-is-decidable.md)
- [Reduction from empty-input non-halting to multi-tape time bounds at least n+1](multi-tape-linear-step-reduction.md)

## Expansion

A good expansion starts by checking the statement against Theorem 3.3 of the source below. The proof then combines the two pages of this folder listed
above; what remains is to match the codes of one-tape machines on the page about the empty input, where a machine may leave its head in place, with
those of this folder.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 2, “Models used,” “Definitions of problems” and “Decidability,” Lemma 2.5 with its proof, and Section 3, Theorem 3.3 with Lemmas 3.1 and 3.2.
