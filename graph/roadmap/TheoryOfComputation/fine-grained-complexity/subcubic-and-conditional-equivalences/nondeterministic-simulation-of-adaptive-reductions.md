# Nondeterministic simulation of adaptive reductions

Let $A$ be a decision problem with a deterministic fine-grained $(a,b)$-reduction to a decision problem $B$. Suppose that for some $\eta>0$ we have $B\in\mathrm{NTIME}(b^{1-\eta})\cap\mathrm{coNTIME}(b^{1-\eta})$.

Carmosino et al. (ITCS 2016, §§1 and 5) state that even for adaptive queries there is a $\delta'>0$ such that

$$
A\in\mathrm{NTIME}\bigl(a(n)^{1-\delta'}\bigr)
\cap\mathrm{coNTIME}\bigl(a(n)^{1-\delta'}\bigr),
$$

where $n$ is the input size of $A$.

**Derived here:** The same conclusion holds for an oracle with non-Boolean replies if its full answer on each size-$s$ query can be certified nondeterministically in time $b(s)^{1-\eta}$. For $a(n)=2^n$, both forms also hold for a zero-error reduction with the stated expected budgets. Neither form requires a separate bound on the number of adaptive rounds.

## Depends on

- [Fine-grained reductions](../fine-grained-hypotheses/fine-grained-reductions.md)
- [Fine-grained reductions with zero error](zero-error-fine-grained-reductions.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

- [Timeout for a computation of bounded expected cost](../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/timeout-at-floor.md)

## Expansion

- Soundness of adaptive query transcripts.
- Existence of a successful branch for each correct answer.
- Worst-case time bound on all branches of the zero-error simulation.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
