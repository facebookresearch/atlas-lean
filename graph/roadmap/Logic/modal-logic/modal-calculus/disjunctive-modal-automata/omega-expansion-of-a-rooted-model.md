# The ω-expansion of a rooted transition model

Let $S$ be a state set with distinguished root $s_0\in S$, let $R_a\subseteq S\times S$ be the transition relation for each action label $a\in A$, and let $V_p\subseteq S$ be the set of states satisfying each proposition symbol $p\in P$. The $\omega$-expansion has as its nodes the finite sequences $((a_1,k_1,s_1),\ldots,(a_n,k_n,s_n))$ of length $n\ge 0$ such that, for every $1\le i\le n$, $a_i\in A$, $k_i\in\mathbb{N}=\{0,1,2,\ldots\}$, $s_i\in S$, and $(s_{i-1},s_i)\in R_{a_i}$.

The empty sequence is the root, with endpoint $s_0$; the endpoint of a nonempty sequence is its last state $s_n$. From any node with endpoint $s$, the $a$-successors are exactly the extensions by one triple $(a,k,t)$ for which $(s,t)\in R_a$ and $k\in\mathbb{N}$. A proposition $p$ holds at a node exactly when the node’s endpoint belongs to $V_p$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi”, Handbook of Modal Logic, Elsevier (2007), pp. 721–756, doi:10.1016/S1570-2464(07)80015-2; Section 8.1, authors’ preprint, p. 24, discussion following Theorem 8.1.
