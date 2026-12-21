# The class PPA

PPA is the class of the total search problems that reduce to LEAF: the search
relations $R$ in TFNP (polynomially balanced, decidable in polynomial time, and total: every input
has a solution) with a search reduction to LEAF, that is, a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$ of $R$, the input $A(x)$ of LEAF has a solution, and
$B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

## Sources

- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: §2, p. 5.
