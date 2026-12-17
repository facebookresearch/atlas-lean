# The labelled constraint separates into twelve subsystem constraints

Fix a ground input $t_{\mathrm{id}}$ over $\Sigma_{\mathrm{id}}$ and use constraint $(R_u,s_{t_{\mathrm{id}}},t)$ from the fixed labelled ground-rule family. Its eight distinct variables are $x_0,x_1,x_2,y_3,y_4,y_5,y_6,y_7$. The superscript $(a)$ denotes constant relabeling, including relabeling of automaton states. The notation $\Sigma^{(a,b)}$ denotes the system of rules $c^{(a)}\to c^{(b)}$ for constants $c$ of $\Sigma$, and $\Pi_j^{(a,b)}$ denotes the system obtained by labeling the left sides of $\Pi_j$ with $a$ and the right sides with $b$, for $j\in\{1,2\}$. A first-order substitution over the combined signature solves the single constraint if and only if that same substitution solves all twelve triples below. Each row gives the rule set, source, and target, in that order.

$$
\begin{array}{lll}
R_{\mathrm{mv}}^{(0)} & x_0 & q_{\mathrm{mv}}^{(0)} \\
R_{\mathrm{mv}}^{(2)} & x_2 & q_{\mathrm{mv}}^{(2)} \\
\Sigma_{\mathrm{mv}}^{(0,1)} & x_0 & x_1 \\
\Sigma_{\mathrm{mv}}^{(2,1)} & x_2 & x_1 \\
R_{\mathrm{id}}^{(4)} & y_4 & q_{\mathrm{id}}^{(4)} \\
R_{\mathrm{id}}^{(6)} & y_6 & q_{\mathrm{id}}^{(6)} \\
\Sigma_{\mathrm{id}}^{(4,3)} & y_4 & y_3 \\
\Sigma_{\mathrm{id}}^{(6,3)} & y_6 & y_3 \\
\Sigma_{\mathrm{id}}^{(4,5)} & y_4 & y_5 \\
\Pi_1^{(0,5)} & x_0 & y_5 \\
\Sigma_{\mathrm{id}}^{(6,7)} & y_6 & y_7 \\
\Pi_2^{(2,7)} & t_{\mathrm{id}}^{(7)}\bullet x_2 & y_7
\end{array}
$$

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid Reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, Springer, 1998, doi:10.1007/3-540-49366-2_2, Section 3.2, constraint (1), Lemma 3 and constraints (2)–(5).
