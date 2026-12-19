# Gersten boundary norm

Let $G$ be a [group](../../../group-basics/group.md) and let $a \in B_1(G;\mathbb{R})$. The Gersten boundary norm of $a$ is

$$
\|a\|_B = \inf_{\substack{A \in C_2(G;\mathbb{R})\\ \partial A=a}}\|A\|_1,
$$

where $C_2(G;\mathbb{R})$ is the space of real $2$-chains, $\partial A$ is the boundary of $A$, and $\|A\|_1$ is the usual $L^1$ norm.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

None.

## Expansion

- Define the real group chain complex of $G$: $C_n(G;\mathbb R)$ the real vector space with basis $G^n$, the boundary map $\partial \colon C_2(G;\mathbb R) \to C_1(G;\mathbb R)$, $\partial(g,h) = g + h - gh$, and $B_1(G;\mathbb R) = \partial C_2(G;\mathbb R)$ (Calegari, 2009, Section 2.4).

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Definition 2.53, p. 29.
