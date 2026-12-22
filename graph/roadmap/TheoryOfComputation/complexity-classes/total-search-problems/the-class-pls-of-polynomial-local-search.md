# The class PLS of polynomial local search problems

The class $\mathsf{PLS}$ consists of the [search relations](search-rel.md) on bitstrings that arise from polynomial local search problems as follows.

A problem specifies a polynomial $p$ with nonnegative integer coefficients, a set of valid instances (possibly empty) and a set $F(x)$ of feasible strings for each input $x$. Validity of $x$ and membership of $s$ in $F(x)$ are decidable in polynomial time. For valid $x$, every $s \in F(x)$ has length at most $p(|x|)$; the strings need not all have the same length.

The problem fixes either minimization or maximization and supplies three polynomial-time algorithms with the following guarantees for each valid $x$:

- $A(x)$ gives a starting point in $F(x)$.
- $B(x,s)$ gives the cost of $s$, a signed binary integer.
- For $s \in F(x)$, $C(x,s)$ either stops or returns a neighbour $t \in F(x)$ with strictly better cost: $B(x,t) < B(x,s)$ for minimization and $B(x,t) > B(x,s)$ for maximization. The algorithm itself specifies the moves.

On a valid instance $x$, the relation accepts exactly the local optima: all $s \in F(x)$ at which $C(x,s)$ stops, whether or not they are reachable from $A(x)$. On an invalid input, the only accepted answer is the empty string.

Starting at $A(x)$ on any valid instance $x$, each move strictly improves the cost within the finite set $F(x)$. The search reaches a local optimum after finitely many moves, possibly zero. With the empty answer on invalid inputs, these relations are total, polynomially balanced and decidable in polynomial time, so $\mathsf{PLS} \subseteq \mathsf{TFNP}$ (see [the class TFNP](tfnp.md)).

A PLS-reduction from a problem $P$ to a problem $Q$ consists of polynomial-time maps $f$ and $g$. For every valid instance $x$ of $P$, $f(x)$ is a valid instance of $Q$, and for every local optimum $s$ of $f(x)$, $g(x,s)$ is a local optimum of $x$. There is no condition on the images of nonoptimal points.

## Sources

- The conventions, reachability result, inclusion in $\mathsf{TFNP}$ and reduction are given by `PLSProblem`, `PLSProblem.solutions`, `PLSProblem.exists_reachable_optimum`, `pls_subset_tfnp` and `PLSRed` in `CSLibExt.Computability.Complexity.PolynomialLocalSearch`.
- [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, *How Easy Is Local Search?* (Journal of Computer and System Sciences 37(1), 1988, §2, pp. 82–84)][johnson1988localsearch] (not read; unverified).
- [T. Roughgarden, *Pure Nash Equilibria and PLS-Completeness* (Stanford CS364A, Lecture 19, 2013, §§2.2–2.3, pp. 4–5)][roughgarden2013pls] (not read; unverified).

[johnson1988localsearch]: <https://doi.org/10.1016/0022-0000(88)90046-3>
[roughgarden2013pls]: <https://theory.stanford.edu/~tim/f13/l/l19.pdf>
