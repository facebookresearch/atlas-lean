# Monotonicity principle for optimal Skorokhod embeddings

In the setting of the [optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md), let $\gamma : S \to \mathbb R$ be Borel measurable, suppose that the problem is well posed, and let $\tau$ be a minimizer. Then there is a $\gamma$-monotone Borel set $\Gamma \subseteq S$ with $((B_t)_{t \le \tau}, \tau) \in \Gamma$ almost surely.

## Depends on

- [The optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md)

## Proof route

If no such set existed, the stop-go pairs met by the stopped and going paths of $\tau$ would carry positive mass under a suitable joining of the randomized stopping time with itself. A capacity argument, Choquet's capacitability theorem applied to a dual capacity on $S \times Y$, shows that a Borel set charged by such a joining contains a compact set that is still charged. On that set one transfers the remaining lifetime of the going paths onto the stopped ones, which keeps the law $\mu$ because both paths end at the same point, and the strict inequality defining stop-go pairs makes the modified stopping rule strictly cheaper, contradicting optimality.

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>, read from the published open-access version: Section 1, Theorem 1.3; Section 5, Theorem 5.7, Proposition 5.8, Lemmas 5.13 and 5.14 and their proofs.
