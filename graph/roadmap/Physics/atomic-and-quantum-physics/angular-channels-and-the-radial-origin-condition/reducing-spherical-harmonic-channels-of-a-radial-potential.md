# Reducing spherical harmonic channels of a radial potential

Let $H=-\Delta+V(|x|)$ on $H^2(\mathbb R^3;\mathbb C)$. Suppose the real radial potential is $V=V_1+V_2$, where $V_1$ is bounded and vanishes at infinity and $\int_0^\infty |V_2(r)|^2r^2\,dr<\infty$. For $\ell=0,1,\dots$ and $m=-\ell,\ldots,\ell$, let $Y_\ell^m$ be a normalized spherical harmonic on the unit sphere: it has angular Laplacian eigenvalue $-\ell(\ell+1)$ and azimuthal index $m$. The subspace of functions $R(r)Y_\ell^m(\omega)$ with $R\in L^2((0,\infty),r^2dr)$ reduces $H$: its orthogonal projection preserves $D(H)$ and commutes there with $H$. The self-adjoint operator $H$ is the orthogonal direct sum of its restrictions to these channels. The projection takes the angular inner product with $Y_\ell^m$ at almost every $r$, then multiplies by $Y_\ell^m$; surface measure is the usual area measure on the unit sphere.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use the order-two weak-derivative space at exponent two, applied componentwise to the real and imaginary parts.
- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Expansion

Attach the polar-coordinate unitary and angular differential expression (10.17)–(10.19), the spherical-harmonic basis in Theorem 10.8, and the core reduction argument of Lemma 2.25 applied on p. 266 to the core from Theorem 10.2.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=277), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, (10.44)–(10.48), pp. 265–266; spherical coordinates (10.16)–(10.19), p. 260, spherical-harmonic basis in Theorem 10.8, p. 263, and Theorem 10.2, p. 258.
