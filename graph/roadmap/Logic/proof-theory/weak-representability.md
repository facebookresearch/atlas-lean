# Weak representability of a numerical relation

Let $F$ be a classical first-order theory with equality whose language contains that of Robinson arithmetic, with the same numerals. Write $F\vdash B$ when the sentence $B$ is derivable in $F$. For an integer $k\ge 1$, a relation $R\subseteq\mathbb N^k$ is weakly representable in $F$ if there is a formula $A$ in the language of $F$ whose free variables are exactly the distinct variables $x_1,\ldots,x_k$, such that for every $\mathbf n=(n_1,\ldots,n_k)\in\mathbb N^k$,

$$
\mathbf n\in R\quad\Longleftrightarrow\quad F\vdash A_{\mathbf n},
$$

where $A_{\mathbf n}$ is the sentence formed by replacing each free occurrence of $x_i$ by $\overline{n_i}$ for $1\le i\le k$. A tuple outside $R$ thus requires nonderivability of the instance, not derivability of its negation.

## Depends on

- [Robinson's arithmetic Q](../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)
- [Numerals](../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md): $\overline n$ here is the numeral of $n$

## Proof depends on

None.

## Sources

- P. Raatikainen, Gödel’s Incompleteness Theorems, Stanford Encyclopedia of Philosophy, substantive revision 8 October 2025, §2.2 (weak representability and its extension to relations).
