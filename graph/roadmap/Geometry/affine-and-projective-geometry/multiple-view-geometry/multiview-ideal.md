# Multiview ideal of a camera arrangement

Let $A=(A_1,\ldots,A_n)$ be an arrangement of real projective cameras, and let $J_A\subseteq(\mathbb P^2_{\mathbb R})^n$ be its joint image. Use a separate triple $p_i=(x_i,y_i,z_i)$ of homogeneous coordinates for each image plane.

The **multiview ideal** $M_A$ is the vanishing ideal of $J_A$ in the complex polynomial ring $\mathbb C[x_1,y_1,z_1,\ldots,x_n,y_n,z_n]$. A polynomial $f$ belongs to $M_A$ when $f(p_1,\ldots,p_n)=0$ for every choice of homogeneous representatives of every tuple of image points in $J_A$.

Source: Definition as stated in S. Agarwal, A. Pryhuber and R. R. Thomas, [*Ideals of the Multiview Variety*, §1, Definitions 1.1–1.2, p. 1](https://arxiv.org/pdf/1812.09470v2#page=1), *IEEE Transactions on Pattern Analysis and Machine Intelligence* 43 (2021), 1279–1292.

## Depends on

- [Joint image map of a camera arrangement](joint-image-map.md)
- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [Ideal of a ring](../../../RingTheory/commutative-rings/ideal.md)

## Proof depends on

None.
