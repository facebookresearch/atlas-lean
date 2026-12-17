# One-half EFX exists for subadditive valuations

Let a nonempty finite set of agents share a finite set of goods, and let each agent $i$ have a [valuation](valuation-profile.md) $v_i$ of sets of goods with nonnegative values, monotone, with $v_i(\emptyset) = 0$, and subadditive: $v_i(S \cup T) \le v_i(S) + v_i(T)$. Then a [complete](is-complete.md) $\tfrac12$-EFX allocation exists: an allocation $X$ of all the goods with $v_i(X_i) \ge \tfrac12\, v_i(X_j \setminus \{g\})$ for all agents $i, j$ and goods $g \in X_j$.

## Sources

- B. Plaut, T. Roughgarden, "Almost Envy-Freeness with General Valuations", SODA 2018; SIAM Journal on Discrete Mathematics 34(2) (2020); arXiv:1707.04769v3, §6, Lemma 6.1, Algorithm 3 and Theorem 6.1 (pp. 22–24), <https://arxiv.org/abs/1707.04769>.
