# Charikar et al. approximation bounds for the smallest grammar problem

The smallest context-free grammar generating a given string can be approximated within a logarithmic factor in polynomial time, LZ78 can be polynomially far from optimal, and approximation within any factor strictly smaller than 8569/8568 is NP-hard.

**Theorem (Charikar et al., 2005).** For a nonempty string $x$ of length $n$ over a finite alphabet, let $m^*(x)$ be the minimum size (total length of right-hand sides) of a context-free grammar whose language is exactly $\{x\}$; thus $1 \le m^*(x) \le n$. Then:

1. There is a polynomial-time algorithm that, given $x$, outputs a grammar for $x$ of size $O\bigl(m^*(x)\,(1 + \log(n/m^*(x)))\bigr)$.
2. The approximation ratio of the grammar produced by the LZ78 parsing is $\Omega(n^{2/3}/\log n)$ on an explicit family of strings, one for each of infinitely many lengths $n$.
3. Unless $\mathrm{P} = \mathrm{NP}$, no polynomial-time algorithm outputs, for every string $x$ over an alphabet whose size may grow with $n$, a grammar of size strictly less than $\tfrac{8569}{8568}\, m^*(x)$.

## Expansion

The upper bound converts the LZ77 factorization of $x$ (without self-references), whose number of phrases is at most $m^*(x)$, into a grammar by maintaining balanced (AVL-style) grammars for prefixes and concatenating them, with overhead logarithmic in the ratio of phrase length to the number of phrases; the additive $1$ keeps the bound meaningful when $m^*(x) = n$. The LZ78 lower bound is an explicit family of strings. The hardness result is a gap-preserving reduction from vertex cover in graphs of bounded degree, whose inapproximability within a fixed constant factor is known; the strings produced use one letter per vertex, so the alphabet grows with the input. NP-completeness of the decision version alone would not give a constant-factor bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Straight-line grammars, their size, and the relation between LZ77 phrases and grammar size.
- Balanced grammar concatenation with logarithmic overhead.
- The gap-preserving reduction from bounded-degree vertex cover.

## Depends on

- [SMALLEST GRAMMAR is NP-complete](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-problems/smallest-grammar-np-complete.md)

## Proof depends on

- [SMALLEST GRAMMAR is NP-complete](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-problems/smallest-grammar-np-complete.md)
- [Size $z$ of the greedy LZ77 factorization](../../../../ComputerScience/string-algorithms/string-attractors-and-repetitiveness-measures/lz77-factorization-size.md)
- [LZ78 incremental parsing and phrase-count bound](../../lz78-incremental-parsing-and-phrase-count-bound.md)

## Sources

- M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai and A. Shelat, "The smallest grammar problem", *IEEE Transactions on Information Theory* 51(7) (2005), 2554–2576, [doi:10.1109/TIT.2005.850116](https://doi.org/10.1109/TIT.2005.850116) (the $O(\log(n/m^*))$-approximation algorithm, the lower bound for LZ78, and the hardness of approximation within $8569/8568$).
