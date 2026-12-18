# Decomposition of the labelled rigid reachability constraint

Let $(R_u,s(u),t)$ be the constraint of the labelled ground-rule family for $u\in T_{\Sigma_{\mathrm{id}}}$. Its fixed finite bottom-up automata are $A_a=(Q_a,\Sigma_a,R_a,\{q_a\})$ for $a\in\{\mathrm{mv},\mathrm{id}\}$. The symbol sets $\Sigma_{\mathrm{mv}}\cup Q_{\mathrm{mv}}$ and $\Sigma_{\mathrm{id}}\cup Q_{\mathrm{id}}$ share only the binary symbol $\bullet$, and $\Pi_1,\Pi_2\subseteq T_{\Sigma_{\mathrm{mv}}}\times T_{\Sigma_{\mathrm{id}}}$ are finite ground rule sets. In the family's labelling notation, $u^{(7)}$ replaces every constant $c$ in $u$ by $c^{(7)}$; positive-arity symbols are unchanged. For $a\in\{\mathrm{mv},\mathrm{id}\}$, the rules $R_a^{(j)}$ relabel constants on both sides by $j$, including state constants. For integer labels $j,h$, the set $\Sigma_a^{(j,h)}$ consists of $c^{(j)}\to c^{(h)}$ for constants $c$ of $\Sigma_a$, and $\Pi_i^{(j,h)}$ consists of $l^{(j)}\to r^{(h)}$ for $l\to r$ in $\Pi_i$, for $i\in\{1,2\}$.

Use the first-order language whose function symbols are those in $R_u,s(u),t$ and whose variables are the eight distinct symbols $x_0,x_1,x_2,y_3,y_4,y_5,y_6,y_7$. For $1\le i\le12$, let $(S_i,a_i,b_i)$ be the rows of the following table, in order:

$$
\begin{array}{c|c|c}
S_i&a_i&b_i\\
\hline
R_{\mathrm{mv}}^{(0)}&x_0&q_{\mathrm{mv}}^{(0)}\\
R_{\mathrm{mv}}^{(2)}&x_2&q_{\mathrm{mv}}^{(2)}\\
\Sigma_{\mathrm{mv}}^{(0,1)}&x_0&x_1\\
\Sigma_{\mathrm{mv}}^{(2,1)}&x_2&x_1\\
R_{\mathrm{id}}^{(4)}&y_4&q_{\mathrm{id}}^{(4)}\\
R_{\mathrm{id}}^{(6)}&y_6&q_{\mathrm{id}}^{(6)}\\
\Sigma_{\mathrm{id}}^{(4,3)}&y_4&y_3\\
\Sigma_{\mathrm{id}}^{(6,3)}&y_6&y_3\\
\Sigma_{\mathrm{id}}^{(4,5)}&y_4&y_5\\
\Pi_1^{(0,5)}&x_0&y_5\\
\Sigma_{\mathrm{id}}^{(6,7)}&y_6&y_7\\
\Pi_2^{(2,7)}&u^{(7)}\bullet x_2&y_7
\end{array}
$$

A substitution in this language solves $(R_u,s(u),t)$ if and only if the same substitution solves $(S_i,a_i,b_i)$ for every $1\le i\le12$.

## Depends on

- [Rigid reachability problems](rigid-reachability-problems.md)
- [Finite bottom-up tree automata](bottom-up-tree-automaton.md)
- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard, and M. Veanes, “Rigid Reachability,” ASIAN (1998), [authors’ proceedings copy](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf), §3.2, Lemma 3 and equations (1)–(5).
