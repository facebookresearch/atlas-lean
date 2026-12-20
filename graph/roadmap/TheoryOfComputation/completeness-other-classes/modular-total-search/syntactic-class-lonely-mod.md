# LONELY_q defines the class PPA_q

For every integer $q \ge 2$, the class of the total search
problems that reduce to LONELY$_q$ (whose valid instances have dimension $n \ge 1$ and
$1 \le |V^*| \le q - 1$ designated vertices) is $\mathsf{PPA}_q$, the class of the total search
problems that reduce to BIPARTITE$_q$. Here a total search problem is a search relation in TFNP
(polynomially balanced, decidable in polynomial time, and total: every input has a solution), and it
reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$ and $B$
computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 5, p. 11, proved in Appendix A, for its Definitions 2.1 and 2.2. The source does not prove the statement for the problems as defined here: the designated node of BIPARTITE$_q$ may be any node here, as in its §1 (p. 1), where Definition 2.1 puts it on the side $V$; and the valid instances of LONELY$_q$ also have $n \ge 1$ and $|V^*| \ge 1$, where Definition 2.2 asks only $|V^*| \le q - 1$ (its reduction (3a) in Appendix A builds instances with $1 \le |V^*| \le q - 1$, and its reduction (3b) assumes $n \ge q - 1$).
