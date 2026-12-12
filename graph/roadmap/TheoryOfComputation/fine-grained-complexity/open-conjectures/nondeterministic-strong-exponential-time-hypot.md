# Nondeterministic Strong Exponential Time Hypothesis (NSETH)

Can unsatisfiability of $k$-CNF formulas be certified substantially faster than exhaustive search? The Nondeterministic Strong Exponential Time Hypothesis states that for every $\varepsilon > 0$ some $k$ has $k$-UNSAT outside $\mathrm{NTIME}(2^{(1-\varepsilon)n})$, with $n$ the number of variables.

For $k \ge 3$, a $k$-CNF formula over the variables $x_1, \dots, x_n$ is encoded canonically as a set of distinct clauses, each a set of at most $k$ literals; so it has at most $(2n+1)^k$ clauses and its encoding length $N$ is at most polynomial in $n$ for fixed $k$. $k$-UNSAT is the set of such encodings of unsatisfiable formulas. Dually, by negating each formula, $k$-TAUT is the set of canonical encodings of tautological DNF formulas whose terms are distinct sets of at most $k$ literals. Running time is measured as a function of $n$; since $N$ is polynomial in $n$ for fixed $k$, a factor polynomial in $N$ can be absorbed by decreasing $\varepsilon$.

**Hypothesis (NSETH).** For every $\varepsilon > 0$ there is $k \ge 3$ such that no nondeterministic multitape Turing machine decides $k$-UNSAT within $2^{(1-\varepsilon)n}$ steps on every input with $n$ variables, for all large enough $n$; in the notation of Carmosino et al., $k$-TAUT $\notin \mathrm{NTIME}(2^{(1-\varepsilon)n})$.

That is, no nondeterministic algorithm, equivalently no proof system with proofs checkable in that time, refutes all unsatisfiable $k$-CNF formulas in time $2^{(1-\varepsilon)n}$ for every $k$.

## Depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)
- [Nondeterministic time classes](../../complexity-classes/time-and-space-complexity-classes/ntime.md)

## Proof depends on

None.

## What would settle it

- A refutation: for some $\varepsilon > 0$, nondeterministic algorithms running in time $2^{(1-\varepsilon)n}$ that certify unsatisfiability of $k$-CNF formulas for every $k$.
- A proof would imply SETH, since a deterministic algorithm for $k$-SAT is a nondeterministic one for its complement, and $\mathsf{NP} \ne \mathsf{coNP}$, since $\mathsf{NP} = \mathsf{coNP}$ would put $k$-UNSAT in nondeterministic polynomial time.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Carmosino, Gao, Impagliazzo, Mihajlin, Paturi and Schneider introduce the hypothesis and show that it rules out deterministic fine-grained reductions from SETH to problems such as 3SUM and APSP (see [Nondeterministic SETH (NSETH) barrier against fine-grained reductions](../subcubic-and-conditional-equivalences/nseth-barrier-to-seth-reductions.md)), and that refuting it would give new circuit lower bounds. The Merlin–Arthur analogue fails: Williams gives Merlin–Arthur proofs that count satisfying assignments of CNF formulas in time $2^{n/2} \cdot \mathrm{poly}(n)$.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 2016 ACM Conference on Innovations in Theoretical Computer Science (ITCS 2016)*, 261–270, https://doi.org/10.1145/2840728.2840746.
- R. Williams, "Strong ETH breaks with Merlin and Arthur: short non-interactive proofs of batch evaluation", *31st Conference on Computational Complexity (CCC 2016)*, LIPIcs 50, Article 2, https://doi.org/10.4230/LIPIcs.CCC.2016.2.
- R. Impagliazzo and R. Paturi, "On the complexity of k-SAT", *Journal of Computer and System Sciences* 62(2) (2001), 367–375, https://doi.org/10.1006/jcss.2000.1727.
