# Decomposition of the packed rigid reachability constraint

For each ground $\Sigma_{\mathrm{id}}$-term $a$, let $C(a)=(R_u,s(a),t)$ be the packed constraint that the [labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md) assigns to the input term $a$; its shared binary symbol $\bullet$ is written $\mathbin{\cdot}$ here. A first-order substitution $\theta$ solves $C(a)$ if and only if the same $\theta$ solves all twelve rigid reachability constraints below. Each row gives the rule set, source term, and target term in that order. Here $R_{\mathrm{mv}}^{(i)}$ and $R_{\mathrm{id}}^{(i)}$ are the automaton transition rules with constants labelled $i$, while $\Sigma^{(i,j)}$ is the set of rules $c^{(i)}\to c^{(j)}$ for the constants $c$ of $\Sigma$; the mixed copies of $\Pi_1$ and $\Pi_2$ label the left and right sides separately.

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
\Pi_2^{(2,7)} & a^{(7)}\mathbin{\cdot}x_2 & y_7
\end{array}
$$

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2, Section 3.2, Lemma 3 and constraints (2)–(5).
