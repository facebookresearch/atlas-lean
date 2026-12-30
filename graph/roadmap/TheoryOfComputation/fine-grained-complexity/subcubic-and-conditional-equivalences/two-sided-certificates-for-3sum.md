# Two-sided certificates for integer 3SUM

Fix a positive integer $c$. Given a set $S$ of $n$ integers of absolute value at most $n^c$, ask whether $x+y+z=0$ for some $x,y,z\in S$, allowing reuse of an element.

Carmosino et al. (ITCS 2016, §§1 and 5) state that both this decision problem and its complement have nondeterministic algorithms running in $\widetilde O(n^{3/2})$ time. That is, for some constant $d\ge 0$, each admits an all-branches time bound of $O(n^{3/2}\log^d(2+n))$.

## Depends on

- [The integer 3SUM and APSP problems](../fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md)
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md)

## Proof depends on

- [The word-RAM model](../fine-grained-hypotheses/the-word-ram-model.md)

## Expansion

- Certificate for a zero-sum triple.
- Certificate size and verification time for the absence of zero-sum triples, including repeated summands.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
