# Positive fixpoint arithmetic

Fix countably many number variables and, for every $k\ge1$, countably many $k$-ary predicate variables. *Terms* are $t::=x\mid0\mid S\,t$ for number variables $x$. *Formulas* are

$$
\varphi::=t\le t'\mid t>t'\mid\varphi\wedge\varphi\mid\varphi\vee\varphi\mid P(t_1,\dots,t_k)\mid(\mu P(x_1,\dots,x_k).\varphi)(t_1,\dots,t_k)\mid(\nu P(x_1,\dots,x_k).\varphi)(t_1,\dots,t_k),
$$

where $P$ is a $k$-ary predicate variable and $x_1,\dots,x_k$ are distinct number variables; $\mu P$ and $\nu P$ bind $P$ and these variables. There is no negation.

Number variables range over $\mathbb N$, the symbols $0$, $S$, $\le$ and $>$ have their usual meaning, and $k$-ary predicate variables range over subsets of $\mathbb N^k$. For fixed values of the other variables, $\varphi$ defines the operator that maps $P\subseteq\mathbb N^k$ to the set of all $(n_1,\dots,n_k)$ that satisfy $\varphi$. This operator is monotone for inclusion, and $\mu P(x_1,\dots,x_k).\varphi$ and $\nu P(x_1,\dots,x_k).\varphi$ denote its least and its greatest fixpoint. A formula without free variables is *true* if it holds in this structure.

Quantifiers over numbers are abbreviations:

$$
\exists x\,\varphi:=(\mu E(x).\,\varphi\vee E(S\,x))(0),\qquad
\forall x\,\varphi:=(\nu A(x).\,\varphi\wedge A(S\,x))(0),
$$

where $E$ and $A$ do not occur in $\varphi$. They have their usual meaning.

## Depends on

- [The least fixed point is a fixed point](../../../../../ComputerScience/programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/the-least-fixed-point-is-a-fixed-point.md), for least and, by duality, greatest fixpoints of monotone maps.

## Expansion

A good expansion checks monotonicity by induction on formulas and proves that the two abbreviations have the meaning of the quantifiers.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>, in the numbering of arXiv:2011.14303v4, Section 4 (not read; unverified), for fixpoint arithmetic. The version without negation, products and higher types is defined here.
