# The stabbing planes proof system

Let $F$ be a finite system of linear inequalities with integer coefficients in $n$ variables $x = (x_1, \dots, x_n)$, defining a polytope $P_F \subseteq [0,1]^n$ (e.g. the standard translation of an unsatisfiable CNF); the refutation predicate is defined for every such finite $F$. A **stabbing planes (SP) refutation** of $F$ is a binary tree whose nodes are labeled by polytopes, such that the root is $P_F$; each internal node $Q$ is labeled by a query $(a, b) \in \mathbb{Z}^n \times \mathbb{Z}$ and has the two children $Q \cap \{a \cdot x \ge b\}$ and $Q \cap \{a \cdot x \le b - 1\}$, discarding the integer-free slab $b - 1 < a \cdot x < b$; and every leaf polytope is empty, as certified by a nonnegative linear combination of its defining inequalities yielding $0 \ge 1$. Each node's defining inequalities are the box inequalities $0 \le x_i \le 1$ together with $F$ and the inequalities added along the path from the root, and the leaf certificate may use the box inequalities. The **size** is the number of nodes, and the **depth** is the maximum number of edges on a root-to-leaf path. The **coefficient size** is the maximum bit length of any entry of any query: for a query $(a,b)$, include every $a_i$ and the threshold $b$. The bit length is $1$ for $z=0$ and $1+\lfloor\log_2|z|\rfloor$ for a nonzero integer $z$. A single-node (query-free) tree has depth $0$ and coefficient size $0$.

## Expansion

Statement prerequisites:

- [Cook–Reckhow propositional proof systems](../../../propositional-logic/propositional-proof-complexity/cookreckhow-propositional-proof-systems.md)
- [Tree-like resolution derivation](../../../propositional-logic/resolution-size-and-width/resolution-tree.md)

## Sources

- P. Beame, N. Fleming, R. Impagliazzo, A. Kolokolova, D. Pankratov, T. Pitassi, R. Robere, "Stabbing planes", ITCS (2018), arXiv:1710.03219.
- N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design", Foundations and Trends in Theoretical Computer Science 14 (2019).
