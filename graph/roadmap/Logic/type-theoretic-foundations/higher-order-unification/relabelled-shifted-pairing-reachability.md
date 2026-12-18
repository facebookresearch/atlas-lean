# Constant relabeling preserves the shifted-pairing tests

Use the signatures $\Sigma_{\mathrm{mv}}$ and $\Sigma_{\mathrm{id}}$ and the systems $\Pi_1,\Pi_2$ of the fixed labelled ground-rule family. The signatures share only the binary symbol $\bullet$, written infix. Every rule of either system has a ground left side over $\Sigma_{\mathrm{mv}}$ and a ground right side over $\Sigma_{\mathrm{id}}$. Write $T_\Sigma$ for the variable-free terms over $\Sigma$ and $u\to_R^*v$ for a finite sequence of zero or more applications of rules from $R$ at subterms. For an integer $a$, let $u^{(a)}$ replace each constant $c$ in $u$ by its fresh copy $c^{(a)}$, leaving positive-arity symbols unchanged. Copies for distinct pairs $(c,a)$ are distinct. For $j\in\{1,2\}$, set $\Pi_j^{(a,b)}=\{u^{(a)}\to v^{(b)}\mid u\to v\in\Pi_j\}$. For pairwise distinct integers $m,n,k,\ell$, every $s\in T_{\Sigma_{\mathrm{mv}}}$, and every $t_{\mathrm{id}},t\in T_{\Sigma_{\mathrm{id}}}$, the following conjunctions are equivalent:

$$
s\to_{\Pi_1}^*t\quad\text{and}\quad t_{\mathrm{id}}\bullet s\to_{\Pi_2}^*t;
$$

$$
s^{(m)}\to_{\Pi_1^{(m,n)}}^*t^{(n)}\quad\text{and}\quad t_{\mathrm{id}}^{(\ell)}\bullet s^{(k)}\to_{\Pi_2^{(k,\ell)}}^*t^{(\ell)}.
$$

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

None.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid Reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, Springer, 1998, doi:10.1007/3-540-49366-2_2, Section 3.1, Lemma 2.
