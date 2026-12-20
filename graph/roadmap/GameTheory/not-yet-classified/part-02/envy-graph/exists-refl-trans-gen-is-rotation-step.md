# Envy-cycle elimination reaches an acyclic envy graph

Let the agents and the goods form
finite sets, each agent $i$ with a monotone valuation $v_i$ on the sets of goods, with
$v_i(\emptyset) = 0$, and let $X$ be a partial allocation, pairwise disjoint bundles $X_i$ of goods,
that is EFX: $v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for all agents $i, j$ and every $g \in X_j$.
The envy graph of an allocation $Y$ has an arc $i \to j$ when $v_i(Y_i) < v_i(Y_j)$, and rotating
$Y$ along a directed cycle $i_1 \to \dots \to i_k \to i_1$ of distinct agents, $k \ge 1$, gives each
$i_l$ the bundle $Y_{i_{l+1}}$, with $i_{k+1} = i_1$, and keeps every other bundle. Then finitely
many such rotations lead from $X$ to a partial allocation $Y$ that is EFX, whose envy graph is
acyclic (no agent reaches itself by a directed walk of positive length), and with
$v_i(X_i) \le v_i(Y_i)$ for every agent $i$.

## Sources

- derived here, for the remark after Definition 1 (p. 8) of B. R. Chaudhury, T. Kavitha, K. Mehlhorn and A. Sgouritsa, *A little charity guarantees almost envy-freeness*, SIAM Journal on Computing 50(4) (2021), 1336–1358 (numbering of arXiv:1907.04596v3, the version read), which, with their Lemma 2, says that cycles can be removed from the envy graph, keeping it acyclic.
