# Pudlák: cutting planes lower bounds via monotone real circuits

Pudlák proved that cutting planes has monotone feasible interpolation by monotone real circuits; combined with exponential monotone real circuit lower bounds this gives exponential lower bounds for cutting planes.

**Theorem (Pudlák, 1997).** Let $A(p, q)$ and $B(p, r)$ be systems of integer linear inequalities over disjoint tuples of $\{0,1\}$-variables $p = (p_1, \ldots, p_n)$, $q$ and $r$, written in the form $\sum_i a_i z_i \ge c$, such that every coefficient of every $p_i$ in $A$ is nonnegative, and such that $A \cup B$ together with the bounds $0 \le z \le 1$ has a cutting-planes refutation of size $s$ (total number of symbols, coefficients in binary). Then there is a monotone real circuit $C$ with $n$ inputs and at most $c_0 s^{a_0}$ gates, for absolute constants $c_0, a_0 \ge 1$, such that for every $a \in \{0,1\}^n$: if $A(a, q)$ has a $\{0,1\}$-solution $q$ then $C(a) = 1$, and if $B(a, r)$ has a $\{0,1\}$-solution $r$ then $C(a) = 0$.

Consequently, consider the clique–coloring inequalities for graphs on $N$ vertices and $k \ge 2$: the edge variables $p_{ij}$ ($1 \le i < j \le N$); the clique system $A$ with variables $q_{l,i}$ ($l \in [k]$, $i \in [N]$) and inequalities $\sum_i q_{l,i} \ge 1$ for every $l$, $q_{l,i} + q_{l',i} \le 1$ for $l \ne l'$, and $p_{ij} - q_{l,i} - q_{l',j} \ge -1$ for $l \ne l'$ and $i \ne j$ (so $A(a, \cdot)$ is solvable iff the graph $a$ has a $k$-clique, and the edge variables occur with nonnegative coefficients); and the coloring system $B$ with variables $r_{i,c}$ ($i \in [N]$, $c \in [k-1]$) and inequalities $\sum_c r_{i,c} \ge 1$ for every $i$ and $-p_{ij} - r_{i,c} - r_{j,c} \ge -2$ for all $i < j$ and $c$ (so $B(a, \cdot)$ is solvable iff $a$ is $(k-1)$-colorable). If every monotone real circuit separating $k$-clique graphs from $(k-1)$-colorable graphs has at least $M$ gates, every cutting-planes refutation of $A \cup B$ has size at least $(M/c_0)^{1/a_0}$. For $k = \lfloor N^{2/3} \rfloor$ the monotone real circuit bound $M = 2^{\Omega((N/\log N)^{1/3})}$ therefore gives cutting-planes refutations of size $2^{\Omega((N/\log N)^{1/3})}$.

## Expansion

For a fixed $a$, evaluate the refutation with $p = a$: every line $\sum b_j q_j + \sum c_k r_k \ge D - \sum a_i p_i$ is split into a $q$-part and an $r$-part, and one tracks, line by line, a real number $D_A(a)$ such that the $q$-part is at least $D_A(a)$ on every solution of $A(a, \cdot)$ and the $r$-part is at least $D - D_A(a)$ on every solution of $B(a, \cdot)$. Addition and positive scaling of lines act on these numbers by addition and scaling, and division with rounding acts by a monotone real function, so all thresholds are computed by a monotone real circuit from the inputs $a$; at the final contradictory line one of the two parts is infeasible, which determines the output. The lower bound is the monotone real circuit bound for clique versus coloring on the linked page.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone real circuits and the monotone feasible interpolation property.
- Line-by-line splitting of cutting-planes inferences into the two sides of an interpolation instance.
- Exponential monotone real circuit lower bounds for separating cliques from colorings.

## Depends on

- [Feasible interpolation](../../automatability-of-proof-systems/feasible-interpolation.md)
- [Monotone real circuits](../../stabbing-planes-and-semi-algebraic-branching/monotone-real-circuit.md)

## Proof depends on

- [Haken–Cook / Pudlák: exponential lower bounds for monotone real circuits](../../stabbing-planes-and-semi-algebraic-branching/haken-cook-monotone-real.md)
- [Feasible interpolation](../../automatability-of-proof-systems/feasible-interpolation.md)
- [Monotone real circuits](../../stabbing-planes-and-semi-algebraic-branching/monotone-real-circuit.md)

## Sources

- P. Pudlák, "Lower bounds for resolution and cutting plane proofs and monotone computations", Journal of Symbolic Logic 62(3) (1997), 981–998, [doi:10.2307/2275583](https://doi.org/10.2307/2275583) (the interpolation theorem for cutting planes with a monotone real circuit of polynomial size, and its application to the clique–coloring inequalities, stated in the introduction and proved in the sections on cutting planes and monotone real circuits).
