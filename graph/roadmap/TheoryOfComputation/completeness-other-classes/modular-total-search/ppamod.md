# The class PPA_q

For $q \in \mathbb{N}$ ($\mathsf{PPA}_q$ is considered for $q \ge 2$),
$\mathsf{PPA}_q$, also written PPA-$q$, is the class of the total search problems that reduce to
BIPARTITE$_q$: the search relations $R$ in TFNP (polynomially balanced, decidable in polynomial
time, and total: every input has a solution) with a search reduction to BIPARTITE$_q$, that is, a
pair of maps $A$ and $B$ computable in polynomial time such that, for every input $x$ of $R$, the
input $A(x)$ of BIPARTITE$_q$ has a solution, and $B(x, y')$ is a solution of $x$ for every solution
$y'$ of $A(x)$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1, p. 1, and §2, p. 10;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: Definition 2, which defines PPA-$k$ by reductions to a variant of BIPARTITE$_k$ (its Definition 1).
