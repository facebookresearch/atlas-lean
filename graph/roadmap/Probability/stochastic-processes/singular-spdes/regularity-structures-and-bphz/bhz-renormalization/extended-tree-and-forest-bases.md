# Canonical representatives and degrees of extended BHZ forests

Write $\mathcal H_1,\widehat{\mathcal H}_2,\mathcal H_\circ$ for the representative sets in (4.10): the fixed points of $K_1$ on $\mathcal F_1$, of $J\widehat K_2$ on $\mathcal F_2$, and of $K$ on $\mathcal F_\circ$, respectively. Here $\mathcal F_i$ consists of colours at most $i$ with both $F$ and $F_i$ admitted in $\mathcal A_i(F,c)$, $\mathcal F_\circ$ consists of single trees with colours at most $1$, and $J$ joins the roots, summing their two node labels and taking the largest root colour. The map $S$ forgets colours and extended labels: $S(F,c,\mathfrak n,\mathfrak o,\mathfrak e)=(F,0,\mathfrak n,0,\mathfrak e)$.

For the second factor of (3.7) on an ordinary tree with $c=\mathfrak o=0$, consider a connected extracted subtree $A$. Before any normalization of fully coloured components, $K$ contracts it to the vertex $[A]$. Substituting the updated extended label of (3.7) in (3.33) gives the raw extended label

$$
\mathfrak o_K([A])=
\left(\sum_{y\in N_A}\bigl(\mathfrak n_A(y)+\pi(\varepsilon-\mathfrak e|_{E_A})(y)\bigr),
\sum_{e\in E_A}t(e)\right)\in\mathbb Z^d\oplus\mathbb Z(L).
$$

The edge restriction in $\pi$ is extended by zero. This formula is for $K$, not for the additional normalization $K_1$.

Extend $|\cdot|_{\mathfrak s}$ additively to $\mathbb Z^d\oplus\mathbb Z(L)$, assigning each generator $t\in L$ its type weight. The two BHZ degrees on $\mathcal F_2$, and on the other representative spaces as in Lemma 5.4, are

$$
\begin{aligned}
|\tau|_-&=\sum_{e\in E_F\setminus E_c} (|t(e)|_{\mathfrak s}-|\mathfrak e(e)|_{\mathfrak s})+\sum_{x\in N_F}|\mathfrak n(x)|_{\mathfrak s},\\
|\tau|_+&=\sum_{e\in E_F\setminus E_{F_2}} (|t(e)|_{\mathfrak s}-|\mathfrak e(e)|_{\mathfrak s})+\sum_{x\in N_F}|\mathfrak n(x)|_{\mathfrak s}+\sum_{x\in N_F\setminus N_{F_2}}|\mathfrak o(x)|_{\mathfrak s}.
\end{aligned}
$$

## Depends on

- [Weighted extraction and contraction of coloured subforests](weighted-subforest-extraction-and-contraction.md)
- [Subcritical rules for decorated trees](subcritical-decorated-tree-rules.md)

## Expansion

Make the one-tree representative in (5.20)–(5.21) and the normalized forest representative of (3.37)–(3.39) explicit before implementing the admissible-label predicate of Definitions 5.23–5.24 or the resulting basis restrictions of Definition 5.26. Keep the types carried by raw contraction distinct from the polynomial and derivative labels and from unit normalization.

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, (3.7), (3.33), (3.37)–(3.39), Definition 4.7 and (4.9)–(4.10), Definitions 5.2–5.3 and Lemma 5.4, pp. 1063–1064, 1077–1079, 1094–1098, 1104–1106, [published article](https://doi.org/10.1007/s00222-018-0841-x). The label of $[A]$ is the direct substitution of (3.7) into (3.33).
