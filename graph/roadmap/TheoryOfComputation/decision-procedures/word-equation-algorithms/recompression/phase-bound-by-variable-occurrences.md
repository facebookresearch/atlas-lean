# A phase bound in terms of variable occurrences

Let $n$ be the total length of the two sides of a satisfiable input word equation, and let $n_v$ count variable occurrences on those sides, not distinct variables. Solutions are nonempty on the occurring variables. For appropriate nondeterministic choices, `WordEqSat` accepts in at most

$$
O\!\left(\log n+n_v^{c n_v}\right)
$$

phases, for a constant $c$. This bound counts the short equations that can occur on an accepting computation without loops, rather than measuring the length of a solution word.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)

## Proof depends on

- [Change in equation length during one phase](change-in-equation-length-per-phase.md)
- [Existence of a length-minimal nonerasing solution](../exists-is-length-minimal-iff.md)
- [A logarithmic phase bound in the solution length](phase-bound-by-solution-length.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Lemma 9, final assertion and its proof (the count of equations of length $O(n_v)$).
