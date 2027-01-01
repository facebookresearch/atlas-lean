# Lifting generators of the Lazard indecomposables

Let $L$ be the [Lazard ring](../lazard-ring.md) in homological grading and let $I=L_{>0}$. Use the [additive coordinate change](lazard-indecomposables.md) with classifying map $\varphi:L\to B=\mathbb Z[b_1,b_2,\ldots]$ and $J=B_{>0}$.

For every integer $n\geq 1$, choose either generator $u_n$ of the image of $(I/I^2)_{2n}$ in $(J/J^2)_{2n}$ under $\varphi$. Thus $u_n$ is one of the two classes $\pm d_n[b_n]$, where $d_n=p$ if $n+1$ is a positive power of a prime $p$, and $d_n=1$ otherwise.

There exist $x_n\in L_{2n}$ with $[\varphi(x_n)]=u_n$ for all $n\geq 1$. For **every** such choice of lifts, the graded homomorphism

$$
\mathbb Z[T_1,T_2,\ldots]\longrightarrow L,\qquad T_n\longmapsto x_n,\qquad |T_n|=2n,
$$

is an isomorphism.

## Depends on

- [Lazard ring](../lazard-ring.md)
- [Lazard indecomposables in additive coordinates](lazard-indecomposables.md)

## Proof depends on

- [Lazard indecomposables in additive coordinates](lazard-indecomposables.md), for injectivity on indecomposables and the description of the image.

## Sources

- Jacob Lurie, *Chromatic Homotopy Theory*, Harvard Math 252x, [Lecture 2, *Lazard’s Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture2.pdf), April 27, 2010, p. 3, Lemma 6, Corollary 7, the choice of lifts following it and Lemmas 8–10.
