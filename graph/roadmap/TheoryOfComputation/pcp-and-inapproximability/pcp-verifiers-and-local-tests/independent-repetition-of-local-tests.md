# Independent repetition multiplies acceptance probabilities

Let $T$ be a local test with a finite nonempty random-string space $R$, sampled uniformly, and a finite query index space $Q$ with $q = |Q|$. For every natural number $k$, its $k$-fold independent repetition $T^{(k)}$ has random strings $R^k$, represented by functions from $\{0,\ldots,k-1\}$ to $R$, and $kq$ queries indexed by $\{0,\ldots,k-1\}\times Q$, counting repeated query positions. Each coordinate uses the original query and decision functions, and the repetition passes on $(r_1, \dots, r_k)$ exactly when $T$ passes on every $r_j$. Then for every proof $\pi$,

$$\mathrm{acc}_{T^{(k)}}(\pi) = \mathrm{acc}_T(\pi)^k.$$

In particular a test with perfect completeness and soundness $1 - \varepsilon$, where $0 \le \varepsilon \le 1$ and soundness denotes an acceptance upper bound, becomes one with perfect completeness and soundness $(1-\varepsilon)^k$ at the cost of $k$ times the queries and randomness. Precisely, for any designated set of complete proofs, acceptance probability $1$ on every proof in that set remains $1$; for any designated set of soundness-tested proofs, an acceptance upper bound $1-\varepsilon$ on every proof in that set becomes $(1-\varepsilon)^k$. Randomness is measured as Shannon information in bits: $H(\mathrm{Unif}(R^k)) = kH(\mathrm{Unif}(R))$. When $k=0$, the empty tuple is the sole random string and acceptance is vacuous, with probability $1$.

## Sources

- Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2009), §18.1 (web edition p. 348), for the soundness bound $1/2 \to 2^{-k}$ under independent repetition; the exact fixed-proof probability equality and the entropy identity are as stated in the declaration.
