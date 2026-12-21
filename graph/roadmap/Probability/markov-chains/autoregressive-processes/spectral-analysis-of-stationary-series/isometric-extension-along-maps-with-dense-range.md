# Isometric extension along maps with dense range

Let $K$ and $L$ be normed fields with mutually inverse field homomorphisms
$\sigma:K\to L$ and $\tau:L\to K$. Let $E$ be a vector space over $K$ and
$F$ a vector space over $L$. Suppose $f:E\to F$ is an additive bijection
with $f(ax)=\sigma(a)f(x)$ for all $a\in K$ and $x\in E$.

Let $H$ and $G$ be complete normed spaces over $K$ and $L$, respectively.
Let $u:E\to H$ and $v:F\to G$ be linear maps with dense ranges, not
necessarily injective. Suppose $\|v(f(x))\|=\|u(x)\|$ for every $x\in E$.

Write $\widehat f:H\to G$ for the $\sigma$-semilinear isometric equivalence
obtained by continuously extending the map induced by $v\circ f$ on
$E/\ker u$, identified with $u(E)$. Then for every $x\in E$,

$$
\widehat f(u(x))=v(f(x)).
$$

## Sources

- Mathlib, [`LinearEquiv.extendOfIsometry_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Extend.lean#L328).
