# Two-arrow snake tiling

Put $D=\{(1,0),(-1,0),(0,1),(0,-1)\}$. An instance consists of a finite set $T$ of square tile types, each with a color on the edge facing each direction in $D$, and two maps $\ell,r\colon T\to D$ with $\ell(t)\ne r(t)$ for every $t\in T$. Let $\epsilon$ be a blank symbol outside $T$. The instance admits a snake if there exist a partial tiling $\tau\colon\mathbb{Z}^2\to T\cup\{\epsilon\}$ and an injective map $p\colon\mathbb{Z}\to\mathbb{Z}^2$ with the following properties. Whenever either arrow of an occupied cell points to another occupied cell, the colors on the facing edges agree. For each $i\in\mathbb{Z}$ the cell $p(i)$ is occupied, and $p(i+1)-p(i)=r(\tau(p(i)))$ and $p(i)-p(i+1)=\ell(\tau(p(i+1)))$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Barbieri, J. Kari and V. Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118; arXiv:2303.17270v1, Section 4.4, modified snake tiling definition before Theorem 4.12 and its use on p. 37.
