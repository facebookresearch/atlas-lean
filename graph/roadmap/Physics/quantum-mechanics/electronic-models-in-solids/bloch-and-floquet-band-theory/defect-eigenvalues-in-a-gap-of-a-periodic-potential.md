# Defect eigenvalues in a gap of a periodic potential

Let $V$ be a smooth real potential on $\mathbb R^d$, $d\ge1$, periodic under a full-rank lattice. Let $(a,b)$ be a bounded open spectral gap of $L=-\tfrac12\Delta+V$ on $L^2(\mathbb R^d)$: it is a component of the complement of $\sigma(L)$ in $\mathbb R$, with both endpoints in the spectrum. Suppose $W$ is real, bounded and Borel measurable and $W(x)\to0$ as $|x|\to\infty$. Both $L$ and the perturbed operator $H=L+W$ have domain $H^2(\mathbb R^d)$.

Every point of $\sigma(H)$ in $(a,b)$ is an isolated eigenvalue of finite multiplicity. Each compact subinterval of $(a,b)$ contains only finitely many eigenvalues, counting multiplicities. If infinitely many distinct defect eigenvalues lie in this gap, they can accumulate only at $a$ or $b$. The perturbation need not create any eigenvalue in the gap.

## Depends on

- [Lattice spanned by a basis matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/crystallographic-restriction-point-groups-and-el/basis-lattice.md): the background repeats under translations by the integer span of a spatial basis; the defect need not repeat.
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the domain $H^2$ is the second-order square-integrable Sobolev space.
- [Densely defined Hilbert operators and their adjoints](../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): both spectral problems are for self-adjoint operators in the whole-space Hilbert space.

## Proof depends on

- [Self-adjointness of the free Laplacian](../../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md): $T=-\tfrac12\Delta$ is self-adjoint on $H^2$, and $T\ge0$. A bounded real multiplier $B$ keeps it self-adjoint on the same domain: by the definition of the adjoint, $\langle(T+B)x,y\rangle=\langle x,z\rangle$ for all $x\in H^2$ exactly when $\langle Tx,y\rangle=\langle x,z-By\rangle$, so $D((T+B)^*)=D(T^*)=H^2$ and $(T+B)^*=T+B$ (Teschl, Theorem 6.4, p. 159). Apply this with $B=V$ and $B=V+W$. The two operators are bounded below by $-\|V\|_\infty$ and $-\|V\|_\infty-\|W\|_\infty$ respectively.
- [Compactness of products of multiplication and Fourier multipliers](../../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/products-of-position-and-fourier-multipliers.md): choose a real $c<\min(0,-\|V\|_\infty-\|W\|_\infty)$. For $T=-\Delta/2$, $W(T-c)^{-1}$ is compact: its position factor vanishes at infinity and its Fourier multiplier $(|p|^2/2-c)^{-1}$ does too.
- [Compact operators as a closed star ideal](../../../../Analysis/not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): write $R_B=(B-c)^{-1}$. Since $WR_L=WR_T(I-VR_L)$, the second resolvent identity $R_H-R_L=-R_HWR_L$ makes the difference compact.
- [Essential Spectrum add compact](../../../../Analysis/not-yet-classified/essential-spectrum/essential-spectrum-add-compact.md): apply compact perturbation invariance to the **bounded self-adjoint resolvents**. No point $1/(E-c)$, $a<E<b$, is in the spectrum of $R_L$, hence none is in the essential spectrum of $R_H$.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md): for the bounded self-adjoint $R_H$, any spectral point outside its essential spectrum is an isolated eigenvalue of finite multiplicity. The map $E\mapsto1/(E-c)$ transports isolation locally and preserves eigenspaces: for $z\ne c$, $(H-z)R_H=I-(z-c)R_H$. Thus no cluster point can lie strictly inside the original gap.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=396), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.8(c), printed p. 386, following (13.4.10)–(13.4.12); Definition 13.4.5(c), p. 384. This is the bounded decaying-perturbation case of the stated band-edge accumulation result.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=185), AMS Graduate Studies in Mathematics 157 (2014), Theorem 6.4, p. 159 (bounded symmetric additions preserve the domain); Theorem 6.19, pp. 171–172, and Lemma 6.23, (6.40), p. 173 (compact resolvent differences and transfer to a background); Lemma 7.21, (7.45), pp. 200–201 (compact product of two decaying multipliers). These are proof inputs, not a second statement of the periodic example.
