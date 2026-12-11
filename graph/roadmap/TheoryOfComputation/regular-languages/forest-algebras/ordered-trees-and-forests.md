# Ordered trees and forests over an alphabet

Let $A$ be a finite alphabet. Trees and forests over $A$ are defined together:

- If $a\in A$ and $s$ is a forest, then $as$ is the tree with root label $a$ and child forest $s$.
- A finite sequence of trees $t_1,\ldots,t_k$ forms the forest $t_1+\cdots+t_k$, in that order. The empty sequence is the empty forest $0$.

Write $H_A$ for the set of these forests. Its monoid operation is concatenation, with identity $0$. A forest language over $A$ is a subset of $H_A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, [“Wreath products of forest algebras, with applications to tree logics”](https://arxiv.org/pdf/1208.6172v2), *Logical Methods in Computer Science* 8(3:19), 2012, §2, pp. 3–4 (the two formation rules, the horizontal monoid and forest languages).
