# Constant relabelling preserves the two shifted-pairing reductions

Let $\Sigma_{\mathrm{mv}}$ and $\Sigma_{\mathrm{id}}$ be ranked signatures with disjoint constants whose only shared symbol is a binary symbol $\bullet$, written infix. Write $T_\Sigma$ for the set of finite ground terms over $\Sigma$, and let $\Pi_1,\Pi_2\subseteq T_{\Sigma_{\mathrm{mv}}}\times T_{\Sigma_{\mathrm{id}}}$ be finite sets of ground rules, directed from the first term to the second. For an integer $j$, obtain $v^{(j)}$ from a ground term $v$ by replacing each constant $c$ by a fresh constant $c^{(j)}$, distinct for each pair $(c,j)$, and leaving positive-arity symbols unchanged. For $i\in\{1,2\}$ and integer labels $j,h$, write $\Pi_i^{(j,h)}=\{l^{(j)}\to r^{(h)}:l\to r\in\Pi_i\}$. For pairwise distinct integers $m,n,k,\ell$, every $s\in T_{\Sigma_{\mathrm{mv}}}$ and all $u,t\in T_{\Sigma_{\mathrm{id}}}$ satisfy the equivalence of the following two conditions:

$$
\begin{aligned}
& s\to_{\Pi_1}^*t \quad\text{and}\quad u\bullet s\to_{\Pi_2}^*t; \\
& s^{(m)}\to_{\Pi_1^{(m,n)}}^*t^{(n)} \quad\text{and}\quad u^{(\ell)}\bullet s^{(k)}\to_{\Pi_2^{(k,\ell)}}^*t^{(\ell)}.
\end{aligned}
$$

Here $\to_R^*$ denotes zero or more ground rewrite steps at arbitrary subterm positions.

## Depends on

- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard, and M. Veanes, “Rigid Reachability,” ASIAN (1998), [authors’ proceedings copy](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf), §3.1, Lemma 2.
