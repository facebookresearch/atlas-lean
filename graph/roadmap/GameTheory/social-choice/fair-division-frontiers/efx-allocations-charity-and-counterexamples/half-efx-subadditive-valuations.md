# One-half EFX exists for subadditive valuations

Let $N$ be a finite nonempty set of agents and $G$ a finite set of indivisible goods with decidable equality. The set $G$ may be empty. Each agent $i \in N$ has a valuation $v_i : 2^G \to \mathbb{R}_{\ge 0}$ that is monotone under inclusion, satisfies $v_i(\varnothing) = 0$ and is subadditive: for all $S,T \subseteq G$,

$$
v_i(S \cup T) \le v_i(S) + v_i(T).
$$

There is a complete $\tfrac12$-EFX allocation: pairwise disjoint bundles $X_i \subseteq G$ indexed by $i \in N$ with union $G$ such that for all $i,j \in N$ (including $i=j$) and every $g \in X_j$,

$$
v_i(X_i) \ge \tfrac12\,v_i(X_j \setminus \{g\}).
$$

When $X_j = \varnothing$, there is no good $g$ to check for that $j$.

## Informally uses

- [Envy-cycle rotation preserves EFX and weakly improves every agent](envy-cycle-rotation-preserves-efx.md)

## Sources

- B. Plaut, T. Roughgarden, "Almost Envy-Freeness with General Valuations", SODA 2018; SIAM Journal on Discrete Mathematics 34(2) (2020); numbering of arXiv:1707.04769v3: §2, and §6, Lemma 6.1, Algorithm 3 and Theorem 6.1 (pp. 22–24).
