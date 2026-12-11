# Root's embedding minimizes strictly convex functions of the stopping time

In the setting of the [optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md), let $h : \mathbb R_+ \to \mathbb R$ be strictly convex and $\gamma(f, t) = h(t)$, and suppose the problem is well posed. Then a minimizer exists, and for every minimizer $\hat\tau$ there is a barrier $R$ with $\hat\tau = \inf\{t \ge 0 : (t, B_t) \in R\}$ almost surely. In particular (SEP) has a solution that is the hitting time of a barrier.

## Depends on

- [The optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md)

## Proof depends on

- [Existence of optimal Skorokhod embeddings](existence-of-optimal-skorokhod-embeddings.md)
- [Monotonicity principle for optimal Skorokhod embeddings](monotonicity-principle-for-optimal-skorokhod-embedding.md)

## Proof route

A minimizer exists by the existence theorem. For $\gamma(f, t) = h(t)$ and $f(s) = g(t)$, strict convexity of $h$ shows that $((f, s), (g, t))$ is a stop-go pair exactly when $t < s$. With $\Gamma$ a $\gamma$-monotone set supporting $\hat\tau$, the barriers

$$R^{cl} = \{(s, x) : g(t) = x \text{ and } t \le s \text{ for some } (g, t) \in \Gamma\}$$

and $R^{op}$, defined with $t < s$, have hitting times $\tau^{cl} \le \hat\tau \le \tau^{op}$ almost surely, and $\tau^{cl} = \tau^{op}$ almost surely by the strong Markov property and the fact that one-dimensional Brownian motion returns to its starting point immediately.

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>, read from the published open-access version: Section 2, Theorem 2.1 and its proof.
