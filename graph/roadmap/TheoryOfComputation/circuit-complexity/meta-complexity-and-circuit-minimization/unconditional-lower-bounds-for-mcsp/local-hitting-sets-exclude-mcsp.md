# Local hitting sets give MCSP lower bounds for the complement class

Let $s(n)$ be a nonnegative integer for each positive integer $n$, with $s(n)=o(2^n/n)$ as $n\to\infty$. For each $n$, let $\mathcal C_n$ be a class of Boolean functions on $\{0,1\}^{2^n}$, and suppose that there is a local map $H_n:\{0,1\}^{s(n)}\to\{0,1\}^{2^n}$ that is a $1/2$-secure hitting-set generator for $\mathcal C_n$. Then, for all sufficiently large $n$, the Boolean function that accepts exactly the truth tables of circuit size at most $s(n)$ does not belong to $\{1-C:C\in\mathcal C_n\}$, where subtraction is pointwise.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Hitting-set generator security](hitting-set-generator-security.md)
- [Local truth-table generator](local-truth-table-generator.md)

## Proof depends on

- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, and Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS (2021), doi:10.4230/LIPIcs.STACS.2021.23, Section 2.6, Lemma 14, p. 23:11.
