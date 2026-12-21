# Envy-cycle rotation preserves EFX and weakly improves every agent

Let the agents and the
goods form finite sets, each agent $i$ with a monotone valuation $v_i$ on the sets of goods, with
$v_i(\emptyset) = 0$. Let $X$ be a partial allocation, pairwise disjoint bundles $X_i$ of goods with
the goods of no bundle forming the pool $P_X$, that is EFX: $v_i(X_j \setminus \{g\}) \le v_i(X_i)$
for all agents $i, j$ and every $g \in X_j$. Let $i_1 \to i_2 \to \dots \to i_k \to i_1$, with
$k \ge 0$, be a directed cycle of distinct agents in the envy graph of $X$, which has an arc
$i \to j$ when $v_i(X_i) < v_i(X_j)$. Let $X'$ give each $i_l$ the bundle $X_{i_{l+1}}$, with
$i_{k+1} = i_1$, and keep every other bundle. Then $X'$ is EFX, $v_i(X_i) \le v_i(X'_i)$ for every
agent $i$, with strict inequality for the agents of the cycle, the bundles of $X'$ are those of $X$,
counted with multiplicity, and $P_{X'} = P_X$.

## Sources

- B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358, Lemma 2 and its proof (pp. 8–9; numbering of arXiv:1907.04596v3, the version read).
