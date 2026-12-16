# Virasoro Lie algebra

The Virasoro algebra is the complex Lie algebra with basis $L_m$ ($m\in\mathbb{Z}$) and $c$, with $c$ central and $[L_m,L_n]=(m-n)L_{m+n}+\frac{c}{12}m(m^2-1)\delta_{m+n,0}$. Setting $c=0$ gives the Witt algebra, the Lie algebra of polynomial vector fields $-z^{m+1}\frac{d}{dz}$ on the punctured complex line.

**Definition.** All vector spaces are over $\mathbb{C}$.

- The **Witt algebra** $W$ has basis $\{d_m:m\in\mathbb{Z}\}$ and bracket $[d_m,d_n]=(m-n)\,d_{m+n}$. It is realized by the derivations $d_m=-z^{m+1}\frac{d}{dz}$ of the Laurent polynomials $\mathbb{C}[z,z^{-1}]$, whose commutators obey this bracket.
- The **Virasoro algebra** $\mathrm{Vir}$ is the vector space with basis $\{L_m:m\in\mathbb{Z}\}\cup\{c\}$ and the bilinear, antisymmetric bracket determined by

    $$
    [L_m,L_n]=(m-n)\,L_{m+n}+\frac{c}{12}\,m(m^2-1)\,\delta_{m+n,0},\qquad [c,L_m]=0\qquad(m,n\in\mathbb{Z}),
    $$

    where $\delta_{m+n,0}$ is $1$ if $m+n=0$ and $0$ otherwise.

This bracket satisfies the Jacobi identity, so $\mathrm{Vir}$ is a Lie algebra; $c$ spans its centre, and the linear map $\mathrm{Vir}\to W$ with $L_m\mapsto d_m$ and $c\mapsto0$ is a surjective Lie algebra homomorphism with kernel $\mathbb{C}c$. The central term vanishes for $m\in\{-1,0,1\}$, so $L_{-1},L_0,L_1$ span a copy of $\mathfrak{sl}(2,\mathbb{C})$. In a representation in which $c$ acts as a scalar, that scalar is called the central charge. That $\mathrm{Vir}$ is the universal central extension of $W$ is a [separate theorem](virasoro-algebra-universal-central-extension.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Tong, *Lectures on String Theory*, University of Cambridge Part III lecture notes ([arXiv:0908.0333v3](https://arxiv.org/abs/0908.0333v3)), §4.5.2, equation (4.44).
- V. G. Kac, A. K. Raina and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations of Infinite Dimensional Lie Algebras*, 2nd edition, Advanced Series in Mathematical Physics 29, World Scientific, 2013, Lecture 1 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.9 (not read; unverified).
