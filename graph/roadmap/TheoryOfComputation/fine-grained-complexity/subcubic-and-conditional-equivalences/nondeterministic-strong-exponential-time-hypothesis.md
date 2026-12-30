# The nondeterministic strong exponential time hypothesis

For fixed integer $k\ge 3$, $k$-UNSAT asks whether a CNF formula on $n$ variables, with at most $k$ literals per clause, has no satisfying assignment. Equivalently one asks whether its negation, a DNF with at most $k$ literals per term, is a tautology ($k$-TAUT). Use formulas without duplicate clauses and measure time in $n$.

The **nondeterministic strong exponential time hypothesis** (NSETH) is the assertion

$$
\forall\varepsilon>0\;\exists k\ge 3,\qquad
k\text{-UNSAT}\notin\mathrm{NTIME}\bigl(2^{(1-\varepsilon)n}\bigr).
$$

Here an unsatisfiable input must have an accepting branch and a satisfiable one must have none. The time bound applies to every branch.

## Depends on

- [ETH and SETH: the variable count and clause width](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

None; this is a definition.

## Expansion

- Encodings of literals and clauses.
- Equivalence of $k$-UNSAT and $k$-TAUT under negation.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
