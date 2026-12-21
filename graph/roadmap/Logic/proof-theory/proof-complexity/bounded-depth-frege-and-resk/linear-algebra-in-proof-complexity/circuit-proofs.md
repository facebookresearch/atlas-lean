# Arithmetic circuit proofs in $\mathbb P_c$

Let $R$ be a semiring and $V$ any set of variables. A $\mathbb P_c(R)$ proof is a finite sequence of equations between circuits over $R$ in variables from $V$. Each line must be an instance of A1–A10, C1 or C2, or follow by one of the four rules below from earlier lines. A nonempty proof proves its last equation. The empty sequence is allowed but proves no equation.

**Circuits.** A circuit is a finite directed acyclic graph with a unique node of out-degree zero, the output. Each leaf (a node of in-degree zero) is labelled by a variable or an element of $R$. Every other node is a $+$ or $\times$ gate with two incoming edges labelled left and right. Both edges may come from the same node and then count separately. In the [arithmetic circuit representation](../../../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md), the leaves are numbered inputs, gates refer only to leaves or earlier gates, and there is a single output. Constants are leaves, not extra gate operands, and subtraction gates are excluded.

Write $F+G$ and $F\cdot G$ for disjoint copies of $F$ and $G$ joined by a new output gate, with $F$ on the left and $G$ on the right. Number the leaves of $F$ before those of $G$ and likewise for the gates. An element of $R$ denotes a single leaf. The rules use the indicated presentations; A1 allows a change of numbering.

**Rules.** From equations among the earlier lines infer

$$
\frac{F=G}{G=F}\qquad
\frac{F=G\quad G=H}{F=H}\qquad
\frac{F_1=G_1\quad F_2=G_2}{F_1+F_2=G_1+G_2}\qquad
\frac{F_1=G_1\quad F_2=G_2}{F_1\cdot F_2=G_1\cdot G_2}.
$$

**Common axioms.** For circuits $F,G,H$:

- A1: $F=G$ if a bijection of nodes preserves the output, all labels and both incoming edges in order.
- A2: $F+G=G+F$.
- A3: $F+(G+H)=(F+G)+H$.
- A4: $F\cdot G=G\cdot F$.
- A5: $F\cdot(G\cdot H)=(F\cdot G)\cdot H$.
- A6: $F\cdot(G+H)=F\cdot G+F\cdot H$.
- A7: $F+0=F$.
- A8: $F\cdot 0=0$.
- A9: $F\cdot 1=F$.
- A10: $a=b+c$ or $a=b\cdot c$ for $a,b,c\in R$ whenever the corresponding equality holds in $R$.

**Circuit axioms.** The subcircuit at a node consists of that node and every node from which a directed path reaches it. Write $F_1\oplus F_2$ or $F_1\otimes F_2$ for any circuit whose output adds or multiplies, respectively, the outputs of subcircuits $F_1,F_2$ in that order, up to renumbering. The subcircuits may share nodes, even their output. The two additional axioms are

$$
\text{C1: } F_1\oplus F_2=F_1+F_2,\qquad
\text{C2: } F_1\otimes F_2=F_1\cdot F_2.
$$

**Measures.** A circuit's size counts all its nodes, including leaves. Its depth is the largest number of edges on a directed path. A proof has one line per equation; its size sums the sizes of both sides of every line and its depth is the maximum of their depths, with zero for the empty sequence.

## Sources

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities* (arXiv:1112.6265v2, §1.1, definitions of the systems) (not read; unverified)][hrubes2015short].

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2
