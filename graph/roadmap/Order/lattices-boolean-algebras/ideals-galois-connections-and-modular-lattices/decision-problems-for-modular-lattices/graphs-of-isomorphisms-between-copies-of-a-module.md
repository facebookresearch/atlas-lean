# Graphs of isomorphisms between copies of a module

Let $R$ be a ring with $1$, let $U$ be an $R$-module, let $n\ge2$, and let $V=U^n$. Write $\operatorname{GL}(U)$ for the group of the invertible $R$-linear maps $U\to U$. For $1\le i\le n$ let $a_i\subseteq V$ be the submodule of the vectors whose places other than $i$ are $0$. For $i\ne j$ and $A\in\operatorname{GL}(U)$ let

$$
\Gamma_{ij}(A)=\{v\in V:v_i=Au,\ v_j=-u\text{ for some }u\in U,\text{ and }v_k=0\text{ for }k\ne i,j\}.
$$

This is a submodule of $a_i+a_j$, and the following holds.

1. $\Gamma_{ji}(A)=\Gamma_{ij}(A^{-1})$. In particular $\Gamma_{ij}(1)=\Gamma_{ji}(1)$.
2. The map $A\mapsto\Gamma_{ij}(A)$ is a bijection from $\operatorname{GL}(U)$ onto the set of the submodules $X$ of $V$ with

    $$
    X+a_i=X+a_j=a_i+a_j,\qquad X\cap a_i=X\cap a_j=0 .
    $$

3. If $i,j,k$ are distinct and $A,B\in\operatorname{GL}(U)$, then $\bigl(\Gamma_{ij}(A)+\Gamma_{jk}(B)\bigr)\cap(a_i+a_k)=\Gamma_{ik}(AB)$.
4. For $A,B\in\operatorname{GL}(U)$ one has $\Gamma_{ij}(A)\cap\Gamma_{ij}(B)=0$ if and only if $Au\ne Bu$ for all $u\in U$ with $u\ne0$.

Up to the sign at the place $j$, the submodule $\Gamma_{ij}(A)$ is the graph of $A$ as a map from the $j$-th copy of $U$ to the $i$-th copy. With this sign the composition in item 3 needs no further sign.

## Depends on

- [Submodule](../../../../Algebra/modules/submodule.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here. It remains to find a place in a textbook on the coordinates of modular lattices for the same description.

## Sources

- The statement in this form and its proof are derived here.
