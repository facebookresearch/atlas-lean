# The NSETH barrier for certifiable oracles

Assume NSETH. Let $B$ be a decision problem with time scale $b(s)\ge 1$ on size-$s$ inputs. Suppose that for some fixed $\eta>0$,

$$
B\in\mathrm{NTIME}\bigl(b(s)^{1-\eta}\bigr)\cap\mathrm{coNTIME}\bigl(b(s)^{1-\eta}\bigr).
$$

Carmosino et al. (ITCS 2016, §§1 and 5) state that there is no deterministic or zero-error fine-grained $(2^n,b)$-reduction from CNF-SAT to $B$. Here $n$ counts variables. A CNF-SAT reduction must in particular meet the budgets on every fixed clause width $k$ with the same exponent saving, independent of $k$. This is the sense in which $B$ is not SETH-hard at scale $b$.

**Derived here:** The exclusion also holds for a non-Boolean oracle $B$ whose complete answer can be certified nondeterministically in time $b(s)^{1-\eta}$.

## Depends on

- [The nondeterministic strong exponential time hypothesis](nondeterministic-strong-exponential-time-hypothesis.md)
- [Fine-grained reductions with zero error](zero-error-fine-grained-reductions.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)
- [ETH and SETH: the variable count and clause width](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Two-sided nondeterministic simulation of adaptive certified oracle replies](two-sided-nondeterministic-simulation-of-adaptive-certified-oracle-replies.md)
- [Worst-case nondeterministic clocks for Las Vegas fine-grained reductions](worst-case-nondeterministic-clocks-for-las-vegas-fine-grained-reductions.md)

## Expansion

- Width-independent CNF-SAT exponent saving for a fixed oracle saving.
- Complementarity of $k$-SAT and $k$-UNSAT on formulas of width at most $k$.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
