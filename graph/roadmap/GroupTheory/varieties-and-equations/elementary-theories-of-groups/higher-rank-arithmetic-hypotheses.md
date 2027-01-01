# Higher rank arithmetic hypotheses of Avni and Meiri

Let $K$ be a number field and $S$ a finite set of places of $K$ containing all archimedean places. Write $K_v$ for the completion at a place $v$, and let $A$ be the ring of $S$-integers, consisting of the elements of $K$ integral at every place outside $S$. Let $G$ be a connected group scheme over $A$ with connected, simply connected, absolutely simple generic fiber $G_K$. Write $\operatorname{rank}_v G$ for the dimension of a maximal $K_v$-split torus of the base change of $G_K$ to $K_v$, and set

$$
\operatorname{rank}_S G=\sum_{v\in S}\operatorname{rank}_v G.
$$

The hypotheses of Setting 1.1 are that $\operatorname{rank}_S G\ge 2$ and at least one of the following holds:

1. $G_K$ is isotropic over $K$, meaning it contains a nontrivial $K$-split torus.
2. $G=\operatorname{Spin}_q$ for a regular quadratic form $q:A^n\to A$, where $n$ is a positive integer, and $\operatorname{rank}_w G\ge 2$ for some $w\in S$. Here $\operatorname{rank}_w G$ is the Witt index of $q$ over $K_w$.

The setting also requires a subgroup $\Gamma\le G(A)$ whose center is trivial and which contains the kernel of the reduction map $G(A)\to G(A/I)$ for some nonzero proper ideal $I$ of $A$. Here $G(R)$ denotes the group of $R$-points for an $A$-algebra $R$.

The **higher rank arithmetic hypotheses** used here consist of Setting 1.1 and the extra requirement of Theorem 1.2 and Corollary 1.4: if $G=\operatorname{Spin}_q$ with $q$ on $A^n$, then $n\ge 9$.

## Depends on

- [Group](../../group-basics/group.md)
- [Center of a group](../../group-basics/group-center.md)

## Sources

- N. Avni and C. Meiri, “On the model theory of higher rank arithmetic groups,” *Duke Mathematical Journal* 172 (2023), no. 13, 2537–2590, https://doi.org/10.1215/00127094-2022-0105. See https://arxiv.org/pdf/2008.01793v2, p. 2, Setting 1.1 for the base hypotheses and Theorem 1.2 and Corollary 1.4 for the additional spin dimension bound.
