# M₀ ∪ M₁ ⊆ M₀ & M₁

Let $S_0$ and $S_1$ be search relations that are complete problems of the
classes $\mathsf M_0$ and $\mathsf M_1$ they define, where the class defined by a search relation is
the class of the total search problems that reduce to it: that is, $S_0 \in \mathsf M_0$ and
$S_1 \in \mathsf M_1$. Then $\mathsf M_0 \cup \mathsf M_1 \subseteq \mathsf M_0 \,\&\, \mathsf M_1$,
where $\mathsf M_0 \,\&\, \mathsf M_1$ is the class of the total search problems that reduce to
$S_0 \,\&\, S_1$, the search relation whose inputs are pairs $(x, b)$ of a bitstring $x$ and a bit
$b$, with the solutions of $x$ as an input of $S_b$ (an input that does not decode as such a pair
has only the empty bitstring as a solution). Here a total search problem is a search relation in
TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a solution),
and it reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$
and $B$ computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. The hypotheses
$S_0 \in \mathsf M_0$ and $S_1 \in \mathsf M_1$ are the setting of the source's statement.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2, which notes this inclusion for classes with complete problems, with the operator in the form used here;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6, which defines the operator, on an instance of each problem and a bit.
