# PPA_2 = PPA

The class $\mathsf{PPA}_2$ of the total search problems that reduce to
BIPARTITE$_2$ equals the class PPA of the total search problems that reduce to LEAF. Here a total
search problem is a search relation in TFNP (polynomially balanced, decidable in polynomial time,
and total: every input has a solution), and it reduces to a search relation $S$ when it has a search
reduction to $S$: a pair of maps $A$ and $B$ computable in polynomial time such that, for every
input $x$, the input $A(x)$ of $S$ has a solution, and $B(x, y')$ is a solution of $x$ for every
solution $y'$ of $A(x)$.

## Sources

- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729v2: Proposition 1, §3.1, p. 6, for its definitions of PPA-2, by reductions to its Bipartite-mod-2 (Definitions 1 and 2), a variant of BIPARTITE$_2$, and of PPA, by reductions to LEAF (§2, p. 5). The source does not prove the statement for $\mathsf{PPA}_2$ defined by BIPARTITE$_2$ as here.
