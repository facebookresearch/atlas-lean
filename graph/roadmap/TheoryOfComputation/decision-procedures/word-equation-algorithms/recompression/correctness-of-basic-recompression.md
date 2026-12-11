# Correctness and complexity of basic recompression

The basic `WordEqSat` algorithm nondeterministically verifies satisfiability of a word equation $U=V$. No run accepts an unsatisfiable equation, and for a satisfiable equation some run accepts. In this formulation solutions assign nonempty words to the occurring variables. To test ordinary satisfiability with erasing images allowed, first guess the variables with empty images and delete their occurrences.

Let $n=|U|+|V|$. If a length-minimal nonerasing solution has length $N$ (the common length of its evaluated sides), existence can be verified in time $O(\operatorname{poly}(n)\log N)$ and space $O(n^2)$, storing an equation of length $O(n)$. This is the version of block compression that records the lengths of the popped blocks.

A phase takes polynomial time in the length of the current equation. Pair and block compression supply the sound and complete steps. When a nonerasing solution exists, a length-minimal one exists, and the logarithmic phase bound supplies an accepting run. The proof permits rejection after an exponential number of steps, counted explicitly: an accepting computation within the polynomial space bound need not repeat a configuration.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)
- [Length-minimal solution of a word equation](../minimal-solutions/length-minimal-solution.md)

## Proof depends on

- [Pair compression for an alphabet partition](partition-pair-compression.md)
- [Block compression after cutting variable boundaries](block-compression-after-cutting.md)
- [Existence of a length-minimal nonerasing solution](../exists-is-length-minimal-iff.md)
- [A logarithmic phase bound in the solution length](phase-bound-by-solution-length.md)
- [Space used by basic recompression](space-used-by-basic-recompression.md)
- [Reduction to nonerasing satisfiability](../exists-satisfies-iff-erase-vars.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Theorem 1, Lemmas 9–11 and the proof of Lemma 11 (the step counter); §2, the reduction to nonerasing solutions.
