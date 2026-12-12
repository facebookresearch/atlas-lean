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

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Section 4.1, Definition 10 and Theorem 11; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 4.1, Definition 10 and the proof of Theorem 11.
