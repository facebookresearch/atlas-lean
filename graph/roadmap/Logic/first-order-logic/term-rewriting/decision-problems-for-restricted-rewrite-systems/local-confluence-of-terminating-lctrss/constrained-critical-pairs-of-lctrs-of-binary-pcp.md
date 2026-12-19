# Constrained critical pairs of the LCTRS of a binary Post correspondence instance

Let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of $N \ge 1$ [dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md) over $\{0, 1\}$ with [nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) and $\alpha_i \neq \beta_i$ for at least one $i \in \{1, \ldots, N\}$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md).

Overlapping the rule $\mathsf{start} \to \mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n))\ [n > 0]$ with a variable-disjoint variant of itself gives the [constrained critical pair](constrained-critical-pairs.md)

$$
\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]
$$

with distinct variables $n$ and $m$.

## Remarks

The source names the constrained critical pair from the rule for $\mathsf{start}$ with distinct variables $n$ and $m$, and states that the rules with left-hand sides $\mathsf{alpha}(n)$ and $\mathsf{beta}(n)$ give rise to further constrained critical pairs that are harmless because for all $n, N > 0$ there are unique $i$ and $m$ satisfying $[N \cdot m + i = n \wedge n > 0]$ (Section 3, proof of Theorem 1, p. 302). Triviality of a constrained critical pair is defined in Section 4, Definition 2 (p. 303).

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Constrained critical pairs of an LCTRS](constrained-critical-pairs.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302, and Section 4, Definition 2, p. 303.
