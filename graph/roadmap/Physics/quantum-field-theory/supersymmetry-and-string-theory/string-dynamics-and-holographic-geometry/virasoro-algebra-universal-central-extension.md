# The Virasoro algebra is the universal central extension of the Witt algebra

The Virasoro algebra, with $[L_m,L_n]=(m-n)L_{m+n}+\frac{c}{12}m(m^2-1)\delta_{m+n,0}$ and $c$ central, is the universal central extension of the Witt algebra; equivalently, the second cohomology of the Witt algebra with trivial complex coefficients is one-dimensional, spanned by the class of $\frac1{12}(m^3-m)\delta_{m+n,0}$.

**Definitions.** All Lie algebras are over $\mathbb{C}$. The Witt algebra $W$, with basis $d_m$, and the Virasoro algebra $\mathrm{Vir}$, with basis $L_m$ and $c$, are as on [Virasoro Lie algebra](virasoro-lie-algebra.md).

- A **central extension** of a Lie algebra $\mathfrak{g}$ is a surjective homomorphism $\pi:\mathfrak{e}\to\mathfrak{g}$ whose kernel is contained in the centre of $\mathfrak{e}$. It is **universal** if for every central extension $\pi':\mathfrak{e}'\to\mathfrak{g}$ there is exactly one homomorphism $f:\mathfrak{e}\to\mathfrak{e}'$ with $\pi'\circ f=\pi$.
- $H^2(\mathfrak{g};\mathbb{C})$ is the space of $2$-cocycles, alternating bilinear $\omega:\mathfrak{g}\times\mathfrak{g}\to\mathbb{C}$ with $\omega([x,y],z)+\omega([y,z],x)+\omega([z,x],y)=0$, modulo the coboundaries $\omega(x,y)=\lambda([x,y])$ for linear $\lambda:\mathfrak{g}\to\mathbb{C}$.

**Theorem.**

1. Every $2$-cocycle on $W$ is cohomologous to exactly one multiple of $\omega_0(d_m,d_n)=\frac{1}{12}(m^3-m)\,\delta_{m+n,0}$, and $\omega_0$ is not a coboundary; hence $H^2(W;\mathbb{C})\cong\mathbb{C}$. The cocycle $\frac{1}{12}m^3\delta_{m+n,0}$ differs from $\omega_0$ by the coboundary of the functional with $\lambda(d_0)=\frac1{24}$ and $\lambda(d_m)=0$ for $m\ne0$.
2. $W$ and $\mathrm{Vir}$ are perfect (each equals its derived algebra; for $\mathrm{Vir}$, $c=2[L_2,L_{-2}]-8L_0$ and $L_0=\frac12[L_1,L_{-1}]$), and the map $\mathrm{Vir}\to W$ with $L_m\mapsto d_m$ and $c\mapsto0$ is a universal central extension of $W$, with one-dimensional kernel $\mathbb{C}c$.

The theorem is pure Lie algebra; its role in string theory and conformal field theory is outside the statement.

## Depends on

- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Proof depends on

- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Sources

- V. G. Kac, A. K. Raina and N. Rozhkovskaya, *Bombay Lectures on Highest Weight Representations of Infinite Dimensional Lie Algebras*, 2nd edition, Advanced Series in Mathematical Physics 29, World Scientific, 2013, Lecture 1.
- I. M. Gelfand and D. B. Fuks, "Cohomologies of the Lie algebra of vector fields on the circle", *Functional Analysis and Its Applications* 2 (1968), 342–343.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.9.
