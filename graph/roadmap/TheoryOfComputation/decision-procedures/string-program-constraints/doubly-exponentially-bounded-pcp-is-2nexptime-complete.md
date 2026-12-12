# Doubly exponentially bounded PCP is 2NEXPTIME-complete

An instance consists of disjoint finite alphabets $\Sigma_1$ and $\Sigma_2$, two maps $f,g:\Sigma_1\to\Sigma_2^*$ extended homomorphically to $\Sigma_1^*$, and a natural number $\ell$ written in unary. It is a yes-instance when there is a nonempty word $w\in\Sigma_1^+$ such that

$$
f(w)=g(w)
\qquad\text{and}\qquad
|f(w)|=2^{2^\ell}.
$$

Deciding whether an instance is a yes-instance is 2NEXPTIME-complete.

## Depends on

- [The Post correspondence problem is undecidable](../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Proof depends on

None.

## Expansion

This node still needs the proof of Theorem 11 split into its two reductions. The full version first reduces an accepting computation of a nondeterministic Turing machine running for doubly exponential time to a doubly exponentially bounded modified Post correspondence instance, using a strategy it describes as similar to the authors' LICS 2022 bounded-PCP argument. It then invokes the cited standard linear reduction from modified PCP, whose first domino is prescribed, to ordinary PCP while preserving the doubly exponential bound. The easy direction guesses and verifies a word of the required length in nondeterministic doubly exponential time.

A proof expansion should state the bounded modified-PCP hardness construction and the bound-preserving reduction as separate pages before using them here. The reference to the LICS 2022 paper records only the dependence stated by the full version; no additional claim from inside that paper is made here.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 4.1, Definition 10 and Theorem 11; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 4.1, Definition 10 and the proof of Theorem 11.
- C. Aiswarya, S. Mal and P. Saivasan, "On the satisfiability of context-free string constraints with subword-ordering", 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), doi:[10.1145/3531130.3533329](https://doi.org/10.1145/3531130.3533329): cited by the full-version proof of Theorem 11 as the earlier bounded-PCP strategy it follows.
