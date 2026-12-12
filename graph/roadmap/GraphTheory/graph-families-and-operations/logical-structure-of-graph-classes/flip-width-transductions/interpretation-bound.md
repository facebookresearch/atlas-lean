# Flip-width bound for first-order interpretations

For each integer $q\ge 0$ there is a computable function $T_q:\mathbb N\to\mathbb N$ with the following property. Let $r,c\ge 1$ be integers, let $G$ be a finite simple graph whose vertices each have one of $c$ colors, and let $\varphi(x,y)$ be a first-order formula of quantifier rank $q$ in the signature of adjacency and those colors. The graph $\varphi(G)$ has vertex set $V(G)$; distinct $u,v$ are adjacent when $G\models\varphi(u,v)\lor\varphi(v,u)$. With $r'=2^q r$,

$$
\mathrm{fw}_r(\varphi(G))\le T_q\bigl(\mathrm{fw}_{r'}(G)\cdot c\bigr).
$$

The width on the right is that of the uncolored graph. In particular, interpreting a class of bounded flip-width yields another such class. One may take $T_0(k)=k$ for every $k$.

## Depends on

- [Flip-width](../flip-width.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [The quantifier-free interpretation bound](quantifier-free-bound.md)
- [Locality on distant pairs of colored vertices](distant-pair-locality.md)
- [Transferring a flipper strategy along short paths](strategy-transfer.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Theorem 8.2, equation (9); Sections 8.2–8.3 and Appendix H, Lemma H.3 and proof of Theorem 8.2.
