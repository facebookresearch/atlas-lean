# Nonemptiness of a Rabin tree automaton as a finite Rabin game

Let $\mathcal{A} = (Q, A, q_0, \Delta, \Omega)$ be a [Rabin tree automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md), with transitions $(q, a, q', q'') \in \Delta \subseteq Q \times A \times Q \times Q$ and accepting pairs written here $\Omega = ((E_1, F_1), \dots, (E_n, F_n))$: a run $\rho$, in the sense of [tree automata on infinite trees](tree-automata-on-infinite-trees.md), is successful if along every infinite path $\pi$ some $k$ has $\mathrm{In}(\rho|\pi) \cap E_k = \emptyset$ and $\mathrm{In}(\rho|\pi) \cap F_k \ne \emptyset$. The pair written $(E_k, F_k)$ here is thus the pair $(F_k, E_k)$ of the linked definition page, whose first set is visited infinitely often and whose second set is not. The trees with a successful run form the [language](infinite-tree-automata-model/rabin-tree-automata/language.md) of $\mathcal{A}$.

If $A$ is empty, first adjoin one fresh letter with no original transitions. Complete $\mathcal{A}$ by a rejecting sink state $\bot \notin Q$, in no $E_k$ and no $F_k$, with the transition $(\bot, a, \bot, \bot)$ for some letter $a$ and a transition $(q, a, \bot, \bot)$ from every state $q$ that has no transition. The *emptiness game* $G_{\mathcal{A}}$ is the [arena](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md) whose vertices are the states of the completed automaton, owned by Eve, and its transitions, owned by Adam. From a state $q$, Eve moves to a transition $(q, a, q', q'')$, choosing a letter $a$ and a pair of successor states, and from such a transition Adam moves to $q'$ or to $q''$; every vertex has an outgoing edge. Each state is colored by itself and each transition by a fresh color that lies in no pair. Eve wins a play if its sequence of colors satisfies the [Rabin objective](../muller-rabin-and-streett-games/muller-rabin-and-streett-objectives.md) with pairs $(F_k, E_k)$ in that page's notation, that is, if the set $I$ of states it visits infinitely often has $I \cap E_k = \emptyset$ and $I \cap F_k \ne \emptyset$ for some $k$.

Then $\mathcal{A}$ accepts some infinite tree if and only if Eve has a positional strategy that wins $G_{\mathcal{A}}$ from $q_0$.

## Depends on

- [Rabin Tree Automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md)
- [Language](infinite-tree-automata-model/rabin-tree-automata/language.md)
- [Tree automata on infinite trees](tree-automata-on-infinite-trees.md)
- [Arenas, strategies and memory structures](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](../muller-rabin-and-streett-games/muller-rabin-and-streett-objectives.md)

## Proof depends on

- [Rabin games are positionally determined for the Rabin player](../muller-rabin-and-streett-games/rabin-games-are-positionally-determined.md)

## Sources

- E. A. Emerson and C. S. Jutla, "The complexity of tree automata and logics of programs", *SIAM Journal on Computing* 29(1) (1999) 132–158, <https://doi.org/10.1137/S0097539793304741> (journal version of the paper in *Proceedings of the 29th IEEE FOCS*, 1988): Section 2.2 (pairs automata), Section 3.2 (the transition diagram as an AND/OR-graph whose OR-nodes are the states and whose AND-nodes are the transitions), Observation 3.1, Section 3.4 (structures contained in the transition diagram) and Theorem 3.2 (linear size model theorem).
