# Deschamps-Gevers joint characterization

With cardinal fully comparable utilities, the separable anonymous Paretian social welfare orderings are leximin, leximax or of utilitarian type; a minimal equity requirement excludes leximax.

**Setting.** Let $n\ge 3$ and let $R$ be a complete preorder on $\mathbb{R}^n$ (a welfarist social welfare ordering). Axioms:

- Strong Pareto and anonymity, as usual.
- Separability: if $u_i=v_i$ and $u'_i=v'_i$ for $i\in S$, while $u_i=u'_i$ and $v_i=v'_i$ for $i\notin S$, then $u\,R\,v\iff u'\,R\,v'$.
- Cardinal full comparability: for all $a\in\mathbb{R}$ and $b>0$, $u\,R\,v\iff (a+bu)\,R\,(a+bv)$, with $a+bu$ taken coordinatewise.
- Minimal equity: there exist $u,v$ and $j\neq k$ with $u_i=v_i$ for $i\notin\{j,k\}$, $v_j<u_j<u_k<v_k$, and $u\,R\,v$.

**Theorem (Deschamps and Gevers 1978).** If $R$ satisfies strong Pareto, anonymity, separability and cardinal full comparability, then $R$ is leximin, or leximax, or of utilitarian type:

$$
\sum_{i=1}^n u_i>\sum_{i=1}^n v_i\ \Longrightarrow\ u\,P\,v .
$$

If in addition $R$ satisfies minimal equity, then $R$ is leximin or of utilitarian type.

**Conventions.** $P$ is the strict part of $R$. Utilitarian type leaves the ranking of vectors with equal sums open. Separability requires $n\ge 3$ to have content beyond Pareto.

## Depends on

- [Leximin social welfare ordering](leximin-social-ordering.md)

## Proof depends on

- [Leximin social welfare ordering](leximin-social-ordering.md)
- [Hammond equity characterization of leximin](hammond-equity-leximin.md)

## Expansion

- Use invariance and separability to study how $R$ trades a gain for one person against a loss for another, depending only on their relative ranks.
- Show that the trade-off rule must be one of three types: favor the worse-off (Hammond equity), favor the better-off, or compare sums.
- In the first case invoke the Hammond characterization to get leximin; symmetric reasoning gives leximax; minimal equity rules out the second.

## Sources

- Deschamps, R., Gevers, L. (1978). [Leximin and utilitarian rules: A joint characterization](https://doi.org/10.1016/0022-0531(78)90068-6). Journal of Economic Theory 17, 143-163.
