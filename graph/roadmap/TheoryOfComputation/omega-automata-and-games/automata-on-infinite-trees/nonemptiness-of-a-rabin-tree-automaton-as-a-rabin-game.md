# Nonemptiness of a Rabin tree automaton as a finite Rabin game

Let $\mathcal{A} = (Q, A, q_0, \Delta, \Omega)$ be a Rabin tree automaton, in the sense of [tree automata on infinite trees](tree-automata-on-infinite-trees.md), with accepting pairs $\Omega = ((E_1, F_1), \dots, (E_n, F_n))$ of sets of states: a run $\rho$ is successful if along every infinite path $\pi$ some $k$ has $\mathrm{In}(\rho|\pi) \cap E_k = \emptyset$ and $\mathrm{In}(\rho|\pi) \cap F_k \ne \emptyset$. The *emptiness game* $G_{\mathcal{A}}$ is the finite game, in the sense of [arenas, strategies and memory structures](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md), whose vertices are the states of $\mathcal{A}$, owned by Eve, and the transitions of $\mathcal{A}$, owned by Adam. From a state $q$, Eve moves to a transition $(q, a, q', q'') \in \Delta$, choosing a letter $a$ and a pair of successor states, and from such a transition Adam moves to $q'$ or to $q''$. Eve wins an infinite play if the set $I$ of states it visits infinitely often satisfies the acceptance condition of $\mathcal{A}$, that is, some $k$ has $I \cap E_k = \emptyset$ and $I \cap F_k \ne \emptyset$ (a [Rabin objective](../muller-rabin-and-streett-games/muller-rabin-and-streett-objectives.md) on the states, with pairs $(F_k, E_k)$ in that page's notation), and she loses a finite play, which ends at a state with no transition; equivalently, $\mathcal{A}$ may first be completed by a rejecting sink state, after which every play is infinite. Then $\mathcal{A}$ accepts some infinite tree if and only if Eve has a positional strategy that wins $G_{\mathcal{A}}$ from $q_0$.

## Depends on

- [Tree automata on infinite trees](tree-automata-on-infinite-trees.md)
- [Arenas, strategies and memory structures](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](../muller-rabin-and-streett-games/muller-rabin-and-streett-objectives.md)

## Proof depends on

- [Rabin games are positionally determined for the Rabin player](../muller-rabin-and-streett-games/rabin-games-are-positionally-determined.md)

## Sources

- E. A. Emerson and C. S. Jutla, "The complexity of tree automata and logics of programs", *SIAM Journal on Computing* 29(1) (1999) 132–158, <https://doi.org/10.1137/S0097539793304741> (journal version of the paper in *Proceedings of the 29th IEEE FOCS*, 1988): Section 2.2 (pairs automata), Section 3.2 (the transition diagram as an AND/OR-graph whose OR-nodes are the states and whose AND-nodes are the transitions), Observation 3.1, Section 3.4 (structures contained in the transition diagram) and Theorem 3.2 (linear size model theorem).
