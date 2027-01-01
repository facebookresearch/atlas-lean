# Courcoubetis–Vardi–Wolper–Yannakakis nested depth-first search

Nonemptiness of a Büchi automaton, the core of on-the-fly LTL model checking, is decided by a nested depth-first search in linear time that needs only two bits per visited state besides the graph, the hash table and the two search stacks.

**Theorem (Courcoubetis, Vardi, Wolper and Yannakakis, 1992).** Let $\mathcal B$ be a Büchi automaton, given as a finite graph with initial state $s_0$ and set of accepting states $F$. The nested depth-first search algorithm, which runs a first depth-first search from $s_0$ and, upon backtracking from each accepting state $f$ in postorder, starts a second depth-first search from $f$ looking for a path back to $f$ (marking states visited by second searches so that each state is visited at most once by them), reports a cycle if and only if some accepting state is reachable from $s_0$ and lies on a cycle, i.e. iff $L(\mathcal B) \ne \emptyset$. It visits every state at most twice and runs in time $O(1 + e)$, where $e$ is the number of edges that leave states reachable from $s_0$. Besides the graph, the hash table and the two search stacks it stores two bits per state, one for each search that has visited the state.

## Expansion

Correctness relies on the postorder property of depth-first search: when the second search from an accepting state $f$ fails, every state it visited cannot lie on a cycle through any accepting state that is backtracked later. Hence states marked by earlier second searches can be safely skipped. Linear time follows because each state is entered at most once by the first search and at most once by all second searches together.

Key unstated prerequisites needed before this node is ready for formalization:

- Lasso characterization of Büchi automaton nonemptiness
- Postorder properties of depth-first search and the reachability invariant of nested searches

## Depends on

- [Lasso characterization of Büchi nonemptiness](../../../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/language-nonempty-iff-has-lasso.md)

## Proof depends on

- [Lasso characterization of Büchi nonemptiness](../../../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/language-nonempty-iff-has-lasso.md)

## Sources

- C. Courcoubetis, M. Vardi, P. Wolper and M. Yannakakis, "Memory-efficient algorithms for the verification of temporal properties", Formal Methods in System Design 1(2–3) (1992), 275–288, [doi:10.1007/BF00121128](https://doi.org/10.1007/BF00121128) (main correctness theorem).
