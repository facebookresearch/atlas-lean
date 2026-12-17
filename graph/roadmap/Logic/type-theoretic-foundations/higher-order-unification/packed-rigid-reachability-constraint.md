# The twelve-argument rigid reachability constraint

Use the fixed labelled ground-rule system $R_u$. Let $\Sigma_{\mathrm{mv}}$ and $\Sigma_{\mathrm{id}}$ be the input signatures of its move and configuration automata, and let $q_{\mathrm{mv}}$ and $q_{\mathrm{id}}$ be their respective sole final states, treated as constants. Write $\mathbin{\cdot}$ for the shared binary symbol. Superscript $(j)$ replaces each constant, including a state constant, by its copy with label $j$ and leaves positive-arity symbols unchanged.

For a ground term $a$ over $\Sigma_{\mathrm{id}}$, take a fresh symbol $f_u$ of arity $12$ and eight pairwise distinct individual variables $x_0,x_1,x_2,y_3,y_4,y_5,y_6,y_7$. Define $C(a)$ to be the rigid reachability constraint $(R_u,s_a,t)$, where

$$
\begin{aligned}
s_a &= f_u(x_0,x_2,x_0,x_2,y_4,y_6,y_4,y_6,y_4,x_0,y_6,a^{(7)}\mathbin{\cdot}x_2),\\
t &= f_u(q_{\mathrm{mv}}^{(0)},q_{\mathrm{mv}}^{(2)},x_1,x_1,q_{\mathrm{id}}^{(4)},q_{\mathrm{id}}^{(6)},y_3,y_3,y_5,y_5,y_7,y_7).
\end{aligned}
$$

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2, Section 3.2, constraint (1).
