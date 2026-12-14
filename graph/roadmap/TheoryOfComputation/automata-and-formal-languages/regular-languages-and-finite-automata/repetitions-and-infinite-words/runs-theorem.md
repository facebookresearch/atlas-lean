# Runs theorem

A word of length n contains fewer than n maximal repetitions, and the exponents of these repetitions sum to less than three n.

**Theorem (Bannai, I, Inenaga, Nakashima, Takeda and Tsuruta, 2017).** Let $w = w_1 \cdots w_n$ be a word over an alphabet $\Sigma$ with $n \ge 1$ (the empty word has no runs, so both strict inequalities below would fail for $n = 0$). A *run* of $w$ is a triple $(i, j, p)$ with $1 \le i < j \le n$ such that $p$ is the least period of $w_i \cdots w_j$, $j - i + 1 \ge 2p$, and the repetition cannot be extended: $w_{i-1} \ne w_{i-1+p}$ (or $i = 1$) and $w_{j+1} \ne w_{j+1-p}$ (or $j = n$). Its exponent is $(j - i + 1)/p$. Then the number of runs of $w$ is less than $n$ (at most $n - 1$), and the sum of the exponents of all runs of $w$ is less than $3n$.

## Expansion

Fix a linear order $<_0$ on $\Sigma$ and let $<_1$ be its reverse. Append an end marker $\#$ not in $\Sigma$, so that $w_{n+1} = \#$, and extend both orders so that $\#$ is smaller than every letter of $\Sigma$ in each of them. For a run $r = (i, j, p)$ the letters $w_{j+1}$ and $w_{j+1-p}$ differ (by maximality if $j \lt n$, and because $w_{n+1} = \#$ if $j = n$); let $\ell_r \in \{0, 1\}$ be an index with $w_{j+1} <_{\ell_r} w_{j+1-p}$, taking $\ell_r = 0$ when both qualify (which happens exactly when $j = n$). A *Lyndon root* of $r$ is an occurrence $w_k \cdots w_{k+p-1}$ with $i \lt k$ and $k + p - 1 \le j$ that is a Lyndon word for $<_{\ell_r}$; since $j - i + 1 \ge 2p$, every run has at least one, and a run of exponent $e$ has at least $\lfloor e \rfloor - 1$ of them. The key lemma states that if $w_k \cdots w_{k+p-1}$ is a Lyndon root of $r$, then it is the longest prefix of $w_k \cdots w_n \#$ that is a Lyndon word for $<_{\ell_r}$. Since the longest Lyndon prefix starting at $k$ for a fixed order is unique, distinct runs have disjoint sets of starting positions of Lyndon roots (for runs with the same order this is immediate, since the root, hence the period and, by maximality, the run, would coincide; for runs with different orders the source shows that the two longest Lyndon prefixes at one position cannot both be roots of runs). All these starting positions lie in $\{2, \dots, n\}$ because $k \gt i \ge 1$, so there are at most $n - 1$ runs. Summing $\lfloor e \rfloor - 1 \ge e - 2$ Lyndon roots per run over all runs, and the source's sharper count of the positions used, gives the bound $3n$ on the sum of exponents.

Key unstated prerequisites needed before this node is ready for formalization:

- Periods of words and maximal repetitions
- Lyndon words and longest Lyndon factors starting at each position
- Lyndon roots of runs with respect to an order and its reverse
- The end-marker convention $w_{n+1} = \#$ with $\#$ smallest in both orders, and the lemma that a Lyndon root of a run is the longest Lyndon prefix starting at its position for the run's order

## Depends on

- [Square-free finite word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-square-free-word.md)
- [Periodicity lemma of Fine and Wilf](../../../decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)

## Proof depends on

- [Square-free finite word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-square-free-word.md)
- [Periodicity lemma of Fine and Wilf](../../../decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)
- [Lyndon word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-lyndon-word.md)

## Sources

- H. Bannai, T. I, S. Inenaga, Y. Nakashima, M. Takeda and K. Tsuruta, "The "runs" theorem", *SIAM Journal on Computing* 46 (2017), 1501–1514, [https://doi.org/10.1137/15M1011032](https://doi.org/10.1137/15M1011032) (main theorem: fewer than $n$ runs and exponent sum less than $3n$, with the Lyndon-root argument for an order and its reverse).
