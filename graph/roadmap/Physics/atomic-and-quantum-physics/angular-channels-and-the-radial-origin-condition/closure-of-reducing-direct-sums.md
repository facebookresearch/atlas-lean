# Closure over an orthogonal family of reducing subspaces

Let $A:D(A)\subseteq\mathcal H\to\mathcal H$ be a densely defined linear operator on a complex Hilbert space. Assume $A$ is closable, meaning that the closure of its graph in $\mathcal H\times\mathcal H$ is the graph of an operator $\overline A$. Let $(\mathcal H_j)_{j\in J}$ be a nonempty finite or countable family of pairwise orthogonal closed subspaces with dense linear span in $\mathcal H$. For each $j$, let $P_j$ be the orthogonal projection onto $\mathcal H_j$ and assume $P_jD(A)\subseteq D(A)$ and $AP_ju=P_jAu$ for every $u\in D(A)$. Define $A_j$ on $P_jD(A)$ by $A_ju=Au$, with values in $\mathcal H_j$. Then each $A_j$ is closable in $\mathcal H_j$ and

$$
\overline A=\bigoplus_{j\in J}\overline{A_j}.
$$

The sum on the right acts by $\sum_{j\in J}u_j\mapsto\sum_{j\in J}\overline{A_j}u_j$ on the vectors with $u_j\in D(\overline{A_j})$ and $\sum_{j\in J}(\|u_j\|^2+\|\overline{A_j}u_j\|^2)<\infty$. Both vector sums converge in the Hilbert space norm.

## Depends on

- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §2.5, Lemma 2.25, (2.101)–(2.102), p. 90.
