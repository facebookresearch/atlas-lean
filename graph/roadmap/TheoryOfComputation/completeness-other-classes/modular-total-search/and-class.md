# The class M₀ & M₁

For search relations $S_0$ and $S_1$, the class of the total search
problems that reduce to $S_0 \,\&\, S_1$, the search relation whose inputs are pairs $(x, b)$ of a
bitstring $x$ and a bit $b$, with the solutions of $x$ as an input of $S_b$ (an input that does not
decode as such a pair has only the empty bitstring as a solution). These are the search relations
$R$ in TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a
solution) with a search reduction to $S_0 \,\&\, S_1$: a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$ of $R$, the input $A(x)$ of $S_0 \,\&\, S_1$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. For classes
$\mathsf M_0$ and $\mathsf M_1$ with complete problems $S_0$ and $S_1$, this is the class
$\mathsf M_0 \,\&\, \mathsf M_1$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §3.2, p. 8, from the operator on an instance of each problem and a bit (its Definition 5);
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6 (the operator on problems).
