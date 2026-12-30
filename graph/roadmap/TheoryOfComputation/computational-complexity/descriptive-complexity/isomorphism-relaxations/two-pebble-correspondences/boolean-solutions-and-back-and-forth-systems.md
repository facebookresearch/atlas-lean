# Boolean solutions of B-ISO are the indicator matrices of back-and-forth systems

Let $G=(V,E_G)$ and $H=(W,E_H)$ be finite nonempty [simple undirected graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md). For a relation $R\subseteq V\times W$ consider the conditions:

- **(T)** every $a\in V$ has a $b$ with $(a,b)\in R$, and every $b\in W$ has an $a$ with $(a,b)\in R$;
- **(F)** for all $(a,b)\in R$ and $a'\in V$ with $a'\ne a$ there is a $b'\in W$ with $(a',b')\in R$, $b'\ne b$, and $b'b\in E_H$ if and only if $a'a\in E_G$;
- **(B)** for all $(a,b)\in R$ and $b'\in W$ with $b'\ne b$ there is an $a'\in V$ with $(a',b')\in R$, $a'\ne a$, and $a'a\in E_G$ if and only if $b'b\in E_H$.

So (F) has two obligations: a neighbour $a'$ of $a$ must be answered by a neighbour $b'$ of $b$, and a vertex $a'\ne a$ that is not a neighbour of $a$ by a vertex $b'\ne b$ that is not a neighbour of $b$. The obligation for $a'=a$ is met by $b'=b$. The same holds for (B).

Let $A,B$ be the adjacency matrices of $G,H$ and $A^c,B^c$ those of the loop-free complements, and use OR for addition and AND for multiplication. For an $m\times n$ matrix $X$ of zeros and ones let $R_X=\{(a,b):X_{ab}=1\}$ be its support.

**Lemma.**

1. $X$ satisfies both $AX=XB$ and $A^cX=XB^c$ if and only if $R_X$ has (F) and (B).
2. $X$ has no zero row and no zero column if and only if $R_X$ has (T).

So the solutions of [$\mathrm{B\text{-}ISO}$](../boolean-isomorphism.md) are exactly the indicator matrices of the relations with (T), (F) and (B). Each of the two equations alone corresponds to one of the two obligations in (F) and in (B).

## Depends on

- [Boolean isomorphism and the system B-ISO](../boolean-isomorphism.md)
- [Back-and-forth systems for the plain two-pebble game on graphs](back-and-forth-systems-for-the-plain-two-pebble-game.md), for the conditions

## Proof depends on

None.

## Expansion

- Source check: compare with the source below.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3), *Journal of Symbolic Logic* 80(3) (2015), 797–844; locators in arXiv:1204.1990v3: §4.2, Definition 4.5, pp. 16–17, for the system, as background. The lemma and its proof are derived here.
