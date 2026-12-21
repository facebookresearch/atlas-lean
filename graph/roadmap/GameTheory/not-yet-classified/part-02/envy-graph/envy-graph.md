# Envy graph

Let each agent $i$ have a monotone valuation $v_i$ on the finite sets of goods,
with $v_i(\emptyset) = 0$, and let $X$ be a partial allocation: pairwise disjoint finite bundles
$X_i$ of goods, one for each agent, with some goods possibly unallocated. The envy graph of $X$ is
the directed graph on the agents with an arc $i \to j$ exactly when $v_i(X_i) < v_i(X_j)$, that is,
when agent $i$ envies the bundle of agent $j$.

## Sources

- B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358, Definition 1 (p. 8; numbering of arXiv:1907.04596v3, the version read); also B. R. Chaudhury, J. Garg and K. Mehlhorn, *EFX exists for three agents*, Journal of the ACM 71(1) (2024), 1–27, the envy graph $E_X$ in §2 (p. 7; numbering of arXiv:2002.05119v3, the version read), which is stated there for three agents with additive valuations.
