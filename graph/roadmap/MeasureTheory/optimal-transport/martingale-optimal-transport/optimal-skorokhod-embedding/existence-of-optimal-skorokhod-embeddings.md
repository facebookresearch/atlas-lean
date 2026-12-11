# Existence of optimal Skorokhod embeddings

In the setting of the [optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md), let $\gamma : S \to \mathbb R$ be lower semicontinuous and bounded from below. Then the problem admits a minimizing stopping time: some solution $\tau$ of (SEP) has $E[\gamma((B_t)_{t \le \tau}, \tau)] = P_\gamma$.

## Depends on

- [The optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md)

## Proof route

The problem is relaxed to randomized stopping times, viewed as measures on $C_0(\mathbb R_+) \times \mathbb R_+$ whose disintegration along Wiener measure stops each path according to a distribution. The randomized stopping times that embed $\mu$ form a nonempty compact set in the weak topology induced by bounded continuous functions, and the cost is lower semicontinuous on it by the portmanteau theorem, so a minimizer exists. On a basis carrying an independent uniform random variable every randomized stopping time is represented by an ordinary stopping time with the same joint law of stopped path and stopping time.

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>, read from the published open-access version: Section 1, Theorem 1.1; Section 3, Theorem 3.14 and Lemma 3.11; Section 4, Theorem 4.1 and its proof.
