# Back-and-forth systems for the plain two-pebble game on graphs

Let $G=(V,E_G)$ and $H=(W,E_H)$ be finite nonempty [simple undirected graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md). For a relation $R\subseteq V\times W$ consider the conditions:

- **(T)** every $a\in V$ has a $b$ with $(a,b)\in R$, and every $b\in W$ has an $a$ with $(a,b)\in R$;
- **(F)** for all $(a,b)\in R$ and $a'\in V$ with $a'\ne a$ there is a $b'\in W$ with $(a',b')\in R$, $b'\ne b$, and $b'b\in E_H$ if and only if $a'a\in E_G$;
- **(B)** for all $(a,b)\in R$ and $b'\in W$ with $b'\ne b$ there is an $a'\in V$ with $(a',b')\in R$, $a'\ne a$, and $a'a\in E_G$ if and only if $b'b\in E_H$.

So (F) has two obligations: a neighbour $a'$ of $a$ must be answered by a neighbour $b'$ of $b$, and a vertex $a'\ne a$ that is not a neighbour of $a$ by a vertex $b'\ne b$ that is not a neighbour of $b$. The obligation for $a'=a$ is met by $b'=b$. The same holds for (B).

**Lemma.** Player II has a winning strategy in the [plain two-pebble game](../../pebble-games/plain-game.md) on $G,H$ from the empty board if and only if there is a relation $R\subseteq V\times W$ with (T), (F) and (B).

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [The plain $k$-pebble game](../../pebble-games/plain-game.md)

## Proof depends on

None.

## Expansion

- Source check: compare with the source below.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3), *Journal of Symbolic Logic* 80(3) (2015), 797–844; locators in arXiv:1204.1990v3: §2, p. 4, rules of play, and §4.3, Lemma 4.8, pp. 18–19, for strategies in the plain two-pebble game, as background. The lemma in this form and its proof are derived here.
