# Quantitative decision problems of mean-payoff automaton expressions are decidable

A *mean-payoff automaton expression* over an alphabet $\Sigma$ is built by the grammar $E ::= A \mid \max(E, E) \mid \min(E, E) \mid \mathrm{sum}(E, E)$, where each $A$ is a deterministic [weighted automaton](weighted-automaton-with-rational-weights.md) over $\Sigma$ read with $\mathrm{LimInfAvg}$ or with $\mathrm{LimSupAvg}$ from [Eval](mean-payoff-value-of-a-real-sequence.md). Its quantitative language $L_E : \Sigma^\omega \to \mathbb R$ is the [language](quantitative-language-of-a-mean-payoff-automaton.md) $L_A$ when $E = A$, and the pointwise maximum, minimum or sum of the languages of the two subexpressions otherwise.

Weights and thresholds are rational numbers, given as pairs of integers written in binary.

**Theorem.** Each of the following problems is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given mean-payoff automaton expressions $E$ and $F$ over $\Sigma$ and a rational $\nu$: whether $\nu \le L_E(w)$ for some $w \in \Sigma^\omega$ (quantitative emptiness, [Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md)), whether $\nu \le L_E(w)$ for every $w$ (quantitative universality, [Universal At](quantitative-universality-at-a-threshold.md)), whether $L_E(w) \le L_F(w)$ for every $w$ (quantitative inclusion) and whether $L_E(w) = L_F(w)$ for every $w$ (quantitative equivalence). When $\Sigma$ is nonempty, the distance $\sup_{w \in \Sigma^\omega} |L_E(w) - L_F(w)|$ is a rational number and can be computed exactly. The algorithms for these problems run in time $2^{2^{2^{2^{p(n)}}}}$ for some polynomial $p$ of the size $n$ of the input.

## Expansion

Pages needed: the synchronized product of the automata of an expression and the mean weight vectors of its simple cycles; the vector set of an expression, the vectors of the values its automata assign to all words, and its description through convex hulls, one for each of the product's strongly connected components (Lemmas 1 and 2 and Theorem 1, pp. 7–8); the computation of these sets for finite sets of cycle vectors (Theorems 2 and 3, pp. 10–11); the set of values of an expression by projections and quantifier elimination in linear real arithmetic, and the reductions for emptiness, universality, inclusion, equivalence and distance (§5, pp. 12–13); and the complexity count (p. 13).

## Remarks

The source's claims beyond the statement above. The maximum, minimum, sum and complement of mean-payoff automaton expressions are again expressible by such expressions: negating every weight of a deterministic $\mathrm{LimInfAvg}$ automaton $A$ and reading the result with $\mathrm{LimSupAvg}$ gives the negation $-L_A$ of the language $L_A$ of $A$, and the same holds with the two values exchanged (§2, p. 6). When the synchronized product of the automata of an expression has a single strongly connected component, the closure of the vectors of values that its automata assign to ultimately periodic words is the convex hull of the mean weight vectors of the product's simple cycles, and the vectors of values of all words can lie outside it (Lemma 1 and Example 1, p. 7). The source also shows that the expressive power of expressions is incomparable with that of nondeterministic automata and with that of alternating ones (Theorem 6) and studies their cut-point languages (Theorem 7) (§6, pp. 14–15). In contrast, for nondeterministic mean-payoff automata [universality, inclusion and equivalence are undecidable](quantitative-universality-of-nondeterministic-mean-payoff-automata.md).

## Depends on

- [Automaton](weighted-automaton-with-rational-weights.md)
- [Eval](mean-payoff-value-of-a-real-sequence.md)
- [Language](quantitative-language-of-a-mean-payoff-automaton.md)
- [Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md)
- [Universal At](quantitative-universality-at-a-threshold.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: weights encoded in binary (§2, p. 4); mean-payoff automaton expressions and their closure properties (§2, p. 6); the vector set, Lemmas 1 and 2, Example 1 and Theorem 1 (§3, pp. 6–8); Theorems 2 and 3 (§4, pp. 10–11); the decision problems, the distance, the complexity and Theorem 4 (§5, pp. 12–13); Theorems 6 and 7 (§6, pp. 14–15). <https://arxiv.org/abs/1006.1492v1>
