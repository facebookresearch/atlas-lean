# Le Breton-Sen decomposability theorem

When alternatives have several components and preferences are separable across them, every strategy-proof rule that reaches all alternatives on a sufficiently rich domain decomposes into independent strategy-proof rules, one per component.

**Setting.** Let $X=X_1\times\cdots\times X_K$ with each $X_k$ finite, $|X_k|\ge 2$. A linear order $\succ$ on $X$ is *separable* if for each $k$ there is a linear order $\succ^k$ on $X_k$ (its *marginal*) such that for all $x\in X$ and $a,b\in X_k$, replacing $x_k=b$ by $a$ yields a $\succ$-better alternative iff $a\succ^k b$. For marginal domains $D_k$ of linear orders on $X_k$, let $D$ be the set of all separable orders whose marginals lie in $D_1,\dots,D_K$. For $N=\{1,\dots,n\}$ let $f:D^N\to X$ be onto and strategy-proof.

**Theorem (Le Breton-Sen 1999).** There are onto strategy-proof rules $f_k:D_k^N\to X_k$ such that for every profile

$$
f(\succ_1,\dots,\succ_n)=\bigl(f_1(\succ_1^1,\dots,\succ_n^1),\dots,f_K(\succ_1^K,\dots,\succ_n^K)\bigr).
$$

Le Breton and Sen prove this on the wider class of rich separable domains.

## Expansion

- Show an onto strategy-proof rule on a rich separable domain is unanimous component by component.
- Using lexicographic separable orders, show each component of the outcome cannot depend on voters' marginal preferences over other components.
- Conclude the k-th component is a strategy-proof onto rule on the k-th marginal domain.

## Depends on

None.

## Proof depends on

- [Barbera-Sonnenschein-Zhou voting by committees](bsz-voting-by-committees.md)

## Sources

- [Le Breton and Sen (1999), Separable preferences, strategyproofness, and decomposability, Econometrica 67, 605-628](https://doi.org/10.1111/1468-0262.00038)
