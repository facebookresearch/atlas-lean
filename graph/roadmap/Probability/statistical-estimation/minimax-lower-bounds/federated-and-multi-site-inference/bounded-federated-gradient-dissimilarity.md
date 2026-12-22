# Bounded gradient dissimilarity across clients

Let $M,d\ge 1$ be integers, let $F_i:\mathbb R^d\to\mathbb R$ be differentiable for $1\le i\le M$, and set $F=M^{-1}\sum_{i=1}^M F_i$. For $G\ge 0$ and $B\ge 1$, the local objectives have $(G,B)$-bounded gradient dissimilarity if, for every $x\in\mathbb R^d$,

$$
\frac{1}{M}\sum_{i=1}^M\|\nabla F_i(x)\|_2^2\le G^2+B^2\|\nabla F(x)\|_2^2,
$$

where $\|\cdot\|_2$ is the Euclidean norm.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)

## Proof depends on

None.

## Sources

- M. Noble, A. Bellet, and A. Dieuleveut, "Differentially Private Federated Learning on Heterogeneous Data," AISTATS (2022), PMLR 151, https://proceedings.mlr.press/v151/noble22a.html, Section 4.2, Assumption 4.
