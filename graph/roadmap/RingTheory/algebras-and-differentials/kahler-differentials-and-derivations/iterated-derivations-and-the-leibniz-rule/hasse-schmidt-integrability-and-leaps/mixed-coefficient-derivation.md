# Mixed coefficients with an index of one are derivations

Let $k$ be a commutative ring, $R$ a commutative $k$-algebra, and $D$ an infinite Hasse–Schmidt $k$-derivation of $R$. Write $G^D_{i,j}$ for the coefficient of $u^iv^j$ in its mixed composition defect, for nonnegative integers $i,j$. For every integer $r\ge 1$, the pure coefficients $G^D_{r,0}$ and $G^D_{0,r}$ vanish, and both $G^D_{1,r}$ and $G^D_{r,1}$ are ordinary $k$-derivations of $R$.

## Depends on

- [The mixed composition defect of a Hasse–Schmidt derivation](mixed-composition-defect.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)

## Proof

Setting either variable to zero reduces the defect series to the identity, so the positive-degree pure coefficients vanish. The series $D(u+v)$, $D(u)$, and $D(v)$ act by $k$-algebra automorphisms on $R[[u,v]]$ fixing $u,v$: the first is obtained from the series map of $D$ by substituting $u+v$ for its parameter, and the other two by substituting $u$ and $v$. Their composition and inverses are multiplicative, so the coefficients of $G^D$ satisfy the two-variable Hasse–Schmidt product rule.

At bidegree $(1,r)$, any splitting of the bidegree between two factors assigns first index zero to one factor. Such a factor vanishes unless its second index is also zero, when its coefficient is $\operatorname{id}_R$. Thus for every $x,y\in R$,

$$
G^D_{1,r}(xy)=xG^D_{1,r}(y)+G^D_{1,r}(x)y.
$$

At bidegree $(r,1)$ the same argument uses the second index. All the coefficient maps are $k$-linear, giving the two derivations.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1, see §1.4, Lemma 1.47, p. 10; the two-variable product rule is in §1.3, Definition 1.27, p. 8.
