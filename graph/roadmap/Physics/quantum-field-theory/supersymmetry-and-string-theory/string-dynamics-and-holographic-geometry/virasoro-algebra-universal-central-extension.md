# The Virasoro algebra is the universal central extension of the Witt algebra

The Virasoro algebra, with basis $L_m$ ($m\in\mathbb{Z}$) and a central element $c$ and bracket $[L_m,L_n]=(m-n)L_{m+n}+\frac{c}{12}m(m^2-1)\delta_{m+n,0}$, is the universal central extension of the Witt algebra; equivalently, the second cohomology of the Witt algebra with trivial complex coefficients is one-dimensional.

**Definitions.** All Lie algebras are over $\mathbb{C}$.

- The **Witt algebra** $W$ has basis $\{d_m:m\in\mathbb{Z}\}$ and bracket $[d_m,d_n]=(m-n)\,d_{m+n}$; it is realized by the derivations $d_m=-z^{m+1}\frac{d}{dz}$ of the Laurent polynomials $\mathbb{C}[z,z^{-1}]$.
- The **Virasoro algebra** $\mathrm{Vir}$ is the vector space with basis $\{L_m:m\in\mathbb{Z}\}\cup\{c\}$ and bilinear bracket

    $$
    [L_m,L_n]=(m-n)\,L_{m+n}+\frac{c}{12}\,m(m^2-1)\,\delta_{m+n,0},\qquad [c,L_m]=0 ,
    $$

    extended antisymmetrically.
- A **central extension** of a Lie algebra $\mathfrak{g}$ is a surjective homomorphism $\pi:\mathfrak{e}\to\mathfrak{g}$ whose kernel is contained in the centre of $\mathfrak{e}$. It is **universal** if for every central extension $\pi':\mathfrak{e}'\to\mathfrak{g}$ there is exactly one homomorphism $f:\mathfrak{e}\to\mathfrak{e}'$ with $\pi'\circ f=\pi$.
- $H^2(\mathfrak{g};\mathbb{C})$ is the space of $2$-cocycles, alternating bilinear $\omega:\mathfrak{g}\times\mathfrak{g}\to\mathbb{C}$ with $\omega([x,y],z)+\omega([y,z],x)+\omega([z,x],y)=0$, modulo the coboundaries $\omega(x,y)=\lambda([x,y])$ for linear $\lambda:\mathfrak{g}\to\mathbb{C}$.

**Theorem.**

1. The bracket above satisfies the Jacobi identity, so $\mathrm{Vir}$ is a Lie algebra, and $c$ spans its centre.
2. Every $2$-cocycle on $W$ is cohomologous to exactly one multiple of $\omega_0(d_m,d_n)=\frac{1}{12}(m^3-m)\,\delta_{m+n,0}$, and $\omega_0$ is not a coboundary; hence $H^2(W;\mathbb{C})\cong\mathbb{C}$. The cocycle $\frac{1}{12}m^3\delta_{m+n,0}$ differs from $\omega_0$ by the coboundary of the functional with $\lambda(d_0)=\frac1{24}$ and $\lambda(d_m)=0$ for $m\ne0$.
3. $W$ and $\mathrm{Vir}$ are perfect (each equals its derived algebra; for $\mathrm{Vir}$, $c=2[L_2,L_{-2}]-8L_0$ and $L_0=\frac12[L_1,L_{-1}]$), and the map $\mathrm{Vir}\to W$ with $L_m\mapsto d_m$ and $c\mapsto0$ is a universal central extension of $W$, with one-dimensional kernel $\mathbb{C}c$.

The Virasoro algebra is the symmetry algebra of the quantized string worldsheet and of two-dimensional conformal field theories, where $c$ acts as a scalar, the central charge; the theorem itself is pure Lie algebra.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. G. Kac, A. K. Raina and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations of Infinite Dimensional Lie Algebras*, 2nd edition, Advanced Series in Mathematical Physics 29, World Scientific, 2013, Lecture 1.
- I. M. Gelfand and D. B. Fuks, "Cohomologies of the Lie algebra of vector fields on the circle", *Functional Analysis and Its Applications* 2 (1968), 342–343.
- M. A. Virasoro, "Subsidiary conditions and ghosts in dual-resonance models", *Physical Review D* 1 (1970), 2933–2936. [doi:10.1103/PhysRevD.1.2933](https://doi.org/10.1103/PhysRevD.1.2933)
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.9.
