# Local generators yield a one-tape MCSP lower bound

Fix a finite work-tape alphabet $\Gamma$ with a distinguished blank symbol. Let $s$ and $t$ map positive integers to positive integers, with $ns(n)/2^n\to 0$ as $n\to\infty$. Suppose that for every positive integer $q$, for all sufficiently large $n$ (with the cutoff allowed to depend on $q$), there is a local map $G_n^{(q)}\colon\{0,1\}^{s(n)}\to\{0,1\}^{2^n}$ that $1/6$-fools randomized one-work-tape machines over $\Gamma$ with at most $q$ states and time bound $t(2^n)$. Then no randomized one-work-tape machine over $\Gamma$ with a fixed finite number of states decides $\mathrm{MCSP}[s]$ in time $t(2^n)$ on truth tables of length $2^n$ with error at most $1/3$ on each input. Here $\mathrm{MCSP}[s]$ uses threshold $s(n)$ at truth-table length $2^n$.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Local truth-table generator](local-truth-table-generator.md)
- [Fooling randomized one-work-tape machines](one-tape-randomized-prg-fooling.md)

## Proof depends on

- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 2.6, Lemma 15, p. 23:11.
