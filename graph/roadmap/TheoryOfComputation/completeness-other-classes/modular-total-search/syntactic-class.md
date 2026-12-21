# The class of total search problems reducible to a problem

For a search relation $S$ on
bitstrings, this is the class of the search relations $R$ in TFNP (polynomially balanced, decidable
in polynomial time, and total: every input has a solution) that have a search reduction to $S$. For
a total $R$, such a reduction is a pair of maps $A$ and $B$ computable in polynomial time such that,
for every input $x$ of $R$, the input $A(x)$ of $S$ has a solution, and $B(x, y')$ is a solution of
$x$ for every solution $y'$ of $A(x)$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §2, p. 10 (many-one reductions, and the class of the search problems that reduce to a complete problem);
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §2, pp. 4–5 (many-one reductions, and PPA as the class of the problems in TFNP that reduce to LEAF).
