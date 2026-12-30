# Nondeterministic certificates for oracle answers

Let $B$ assign one answer to each valid query $x$ of size $s$. A nondeterministic algorithm **certifies answers** in time $t(s)$ if every branch halts within $O(1+t(s))$ steps, either failing or returning an answer. At least one branch returns $B(x)$, and no branch returns a different answer. The time includes guessing and writing the entire answer.

For a decision problem, $\mathrm{NTIME}(t)$ means that a nondeterministic machine halts within $O(1+t(s))$ steps on every branch and has an accepting branch exactly on yes-instances. Membership in $\mathrm{coNTIME}(t)$ means that the complement belongs to $\mathrm{NTIME}(t)$. Thus the two-sided requirement for a Boolean answer is $B\in\mathrm{NTIME}(t)\cap\mathrm{coNTIME}(t)$: one machine certifies yes and another certifies no.

Use the word-RAM operations with nondeterministic bit choices. Allow words large enough to address the computation, of $O(\log(2+T))$ bits at time scale $T$: logarithmic in the size parameter for polynomial scales and $O(n)$ bits at scale $2^n$.

## Depends on

- [The word-RAM model](../fine-grained-hypotheses/the-word-ram-model.md)
- [One word-RAM instruction](../fine-grained-hypotheses/step.md), for register tests and output writes on each branch.
- [Bitstring encodings](../../complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md), for the optional reply: the empty string for failure or a zero tag followed by the entire answer code for success (one payload bit for a Boolean).

## Proof depends on

None; this is a definition.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
