# Finite products of absolutely summable families

Let $R$ be a complete commutative normed ring, let $\iota$ be a finite type and $\kappa$ any type. For each $i \in \iota$ let $f_i \colon \kappa \to R$ be a family whose norms are summable, $\sum_{k \in \kappa} \lVert f_i(k) \rVert < \infty$, and which has unconditional sum $a_i = \sum_{k \in \kappa} f_i(k)$. Then the family $x \mapsto \prod_{i \in \iota} f_i(x(i))$, indexed by the functions $x \colon \iota \to \kappa$, has unconditional sum $\prod_{i \in \iota} a_i$:

$$
\sum_{x \colon \iota \to \kappa} \prod_{i \in \iota} f_i(x(i)) = \prod_{i \in \iota} \sum_{k \in \kappa} f_i(k).
$$

The norm is only submultiplicative, $\lVert a b \rVert \le \lVert a \rVert \lVert b \rVert$; when $\iota$ is empty both sides equal $1$. This is the infinite-sum version of expanding a finite product of finite sums.

## Sources

- [`MetaMathlibExt.hasSum_prod_pi_of_summable_norm`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Algebra/InfiniteSum/ProdPi.lean#L78-L82).
