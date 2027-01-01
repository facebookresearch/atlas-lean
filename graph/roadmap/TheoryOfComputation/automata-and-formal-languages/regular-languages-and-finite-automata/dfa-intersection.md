# Intersection by a product automaton

Let $M_1$ and $M_2$ be deterministic automata over the same alphabet, accepting languages $L_1$
and $L_2$. The alphabet and the state sets may be infinite.

The product automaton starts at the pair of start states and applies each automaton's transition
to its own component on each input letter. With a pair accepting exactly when both components
are accepting, the product recognizes $L_1 \cap L_2$.
