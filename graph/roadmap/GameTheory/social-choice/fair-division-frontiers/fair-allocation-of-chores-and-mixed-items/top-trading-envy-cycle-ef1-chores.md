# Top-trading envy-cycle elimination gives EF1 for monotone chores

Let finitely many agents, at least one, have real-valued monotone costs $c_i : 2^M \to \mathbb{R}$ on the subsets of a finite set $M$ of chores ($S \subseteq T$ implies $c_i(S) \le c_i(T)$), and list the chores once each. For a partial allocation $A$ with bundles $A_i$, agent $i$ envies agent $k$ if $c_i(A_k) < c_i(A_i)$, and $i$ is a sink of the envy graph if it envies nobody. The top-trading envy graph has an edge from $i$ to $k$ if $i$ envies $k$ and $c_i(A_k) \le c_i(A_j)$ for every agent $j$; swapping the bundles along a cycle of at least two distinct agents of this graph gives each agent of the cycle the bundle of the agent it points to and leaves every other bundle as it is. The allocation $A$ is EF1 for chores if for all agents $i$ and $k$ with $A_i \ne \emptyset$ there is $e \in A_i$ with $c_i(A_i \setminus \{e\}) \le c_i(A_k)$. Start with no chore assigned and repeat the steps of top-trading envy-cycle elimination: if no agent is a sink, swap the bundles along a cycle of the top-trading envy graph; otherwise give the next chore of the list to a sink. Then:

1. every sequence of steps is finite, whatever cycles and sinks are chosen;
2. every allocation reached is EF1 for chores, and every state reached from which no step is possible has given out every chore;
3. some sequence of steps gives out every chore;
4. every allocation $A$ reached with every chore given out assigns every chore and is EF1 for chores, and for all agents $i$ and $k$ with $A_i \cup A_k \ne \emptyset$ there is a chore $j \in A_i \cup A_k$ with $c_i(A_i \setminus \{j\}) \le c_i(A_k \setminus \{j\})$.

## Depends on

- [Is EF1](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-ef1.md)
- [Envy cycle](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-envy-cycle.md)

## Proof depends on

- [Envy-cycle rotation preserves EFX and weakly improves every agent](../efx-allocations-charity-and-counterexamples/envy-cycle-rotation-preserves-efx.md)

## Sources

- U. Bhaskar, A. R. Sricharan and R. Vaish, "On Approximate Envy-Freeness for Indivisible Chores and Mixed Resources", APPROX/RANDOM 2021, LIPIcs 207, 1:1–1:23, doi:10.4230/LIPIcs.APPROX/RANDOM.2021.1: Section 3 (envy graph, top-trading envy graph, cycle-swapped allocation, EF1), Section 5.1 (Algorithm 2, Theorem 3) and Section 5.2 (Lemmas 6–10), for valuations $v_i = -c_i$, monotone non-increasing, with EF1 stated with a chore of either bundle removed (the last clause of item 4). Full version: arXiv:2012.06788.
