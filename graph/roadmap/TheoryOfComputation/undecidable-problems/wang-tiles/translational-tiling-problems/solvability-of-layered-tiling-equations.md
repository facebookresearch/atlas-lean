# Solvability of layered tiling equations

Let $G=\mathbb Z^d\times G_0$ be an explicitly given finitely generated abelian group, with $G_0$ explicitly given and finite abelian. Let $J,M\ge1$ and $N>M$ be integers. For $1\le m\le M$ and $1\le j\le J$, let $F_j^{(m)}\subseteq G$ be finite and nonempty, and let $E_0^{(m)}\subseteq G_0$. In the extra cyclic coordinate $\mathbb Z/N\mathbb Z$, use the residue of $m$ to label the $m$th layer. Set

$$
\widetilde F_j=\biguplus_{m=1}^M F_j^{(m)}\times\{m\},\qquad
\widetilde E_0=\biguplus_{m=1}^M E_0^{(m)}\times\{m\}.
$$

There exist sets $A_1,\ldots,A_J\subseteq G$ such that **the same** translation sets solve every equation

$$
\biguplus_{j=1}^J (A_j\oplus F_j^{(m)})=\mathbb Z^d\times E_0^{(m)}\qquad (1\le m\le M)
$$

if and only if there are sets $\widetilde A_j\subseteq G\times(\mathbb Z/N\mathbb Z)$ solving the single equation

$$
\biguplus_{j=1}^J(\widetilde A_j\oplus\widetilde F_j)=\mathbb Z^d\times\widetilde E_0.
$$

In the forward direction take $\widetilde A_j=A_j\times\{0\}$. Conversely, nonemptiness in every tile layer forces each translation to preserve $\{1,\ldots,M\}$ in $\mathbb Z/N\mathbb Z$. Since $N>M$, its cyclic coordinate is zero. Slicing at each $m$ recovers the original equations. In particular the construction keeps a single tile when $J=1$.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

None.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidable translational tilings with only two tiles, or one nonabelian tile*](https://doi.org/10.1007/s00454-022-00426-4), *Discrete & Computational Geometry* 70 (2023), 1652–1706. [arXiv:2108.07902v1](https://arxiv.org/abs/2108.07902v1), Theorem 1.15 (the construction) and §3, proof of part (ii) (the equivalence of solvability stated here).
