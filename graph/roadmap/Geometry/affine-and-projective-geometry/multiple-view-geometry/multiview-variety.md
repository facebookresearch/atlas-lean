# Multiview variety of a camera arrangement

Let $K$ be an algebraically closed field (in particular, $K$ may be $\mathbb C$), and let $A_1,\ldots,A_n$ be $n\ge 2$ camera matrices of size $3\times 4$ and rank $3$ over $K$. For each $i$, the one-dimensional kernel of $A_i$ represents its focal point $f_i\in\mathbb P^3_K$.

The **multiview variety** $V_A$ is the Zariski closure in $(\mathbb P^2_K)^n$ of the image of the map

$$
\mathbb P^3_K\setminus\{f_1,\ldots,f_n\}\longrightarrow (\mathbb P^2_K)^n,\qquad
[q]\longmapsto ([A_1q],\ldots,[A_nq]).
$$

Sources:

- As stated in C. Aholt, B. Sturmfels and R. Thomas, [*A Hilbert Scheme in Computer Vision*, §1, eq. (1), p. 1, and the opening of §2, p. 3](https://arxiv.org/pdf/1107.2875v1#page=1).
- S. Agarwal, A. Pryhuber and R. R. Thomas, *Ideals of the Multiview Variety*, §1, Definitions 1.1–1.2, p. 1, *IEEE Transactions on Pattern Analysis and Machine Intelligence* 43 (2021), 1279–1292.

## Depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Proof depends on

None.
