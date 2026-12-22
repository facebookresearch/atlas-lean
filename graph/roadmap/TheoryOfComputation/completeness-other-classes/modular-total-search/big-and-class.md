# The class of the operator & on finitely many classes

For a finite set
$I \subseteq \mathbb{N}$ of indices and search relations $S_i$ ($i \in \mathbb{N}$), the class of
the total search problems that reduce to $\&_{i \in I} S_i$, the search relation whose inputs are
pairs $(x, i)$ of a bitstring $x$ and an index $i \in I$, with the solutions of $x$ as an input of
$S_i$ (any other input has only the empty bitstring as a solution). These are the search relations
$R$ in TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a
solution) with a search reduction to $\&_{i \in I} S_i$: a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$ of $R$, the input $A(x)$ of $\&_{i \in I} S_i$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. For classes
$\mathsf M_i$ ($i \in I$) with complete problems $S_i$, this is the class
$\&_{i \in I} \mathsf M_i$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2 (its Theorem 1 combines finitely many classes with the operator);
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §3.2, pp. 7–8 (the operator on finitely many problems, after Definition 5, and the class it gives).
