# The equal-time commutator projects onto the retained modes

The canonical commutator at two points in the box is a finite Fourier kernel. It equals a scalar times the identity on every finite-particle state.

**Theorem.** Use the [finite-mode real scalar field](finite-mode-scalar-field.md) with $L>0$, $V=L^3$, $m>0$, $K=-K$ finite and nonempty, and its finite-particle domain $\mathcal D_K$. Let $D_K$ be the [retained Fourier kernel](fourier-probe-projection.md). For all $t\in\mathbb R$ and positions $x,y$ on the periodic cube at that same time,

$$
[\phi_K(t,x),\pi_K(t,y)]=iD_K(x-y)I,\qquad D_K(z)=\frac{1}{V}\sum_{k\in K}e^{ik\cdot z}.
$$

At equal time one also has $[\phi_K(t,x),\phi_K(t,y)]=[\pi_K(t,x),\pi_K(t,y)]=0$ on $\mathcal D_K$. The kernel is a trigonometric polynomial, not a Dirac delta.

## Derivation

Only a creation operator paired with the annihilator of the same mode contributes. Their two contributions to the mixed commutator are $i e^{ik\cdot(x-y)}/(2V)$ and $i e^{-ik\cdot(x-y)}/(2V)$. They sum to the stated kernel because $K=-K$. For two fields or two momenta the contributions subtract and cancel after $k\mapsto-k$. The time phases cancel only because the two times agree in this calculation. For integration against probes, use the [smeared commutator](smeared-field-commutator.md).

## Depends on

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)
- [The finite Fourier kernel for a spatial field probe](fourier-probe-projection.md)

## Proof depends on

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)
- [The finite Fourier kernel for a spatial field probe](fourier-probe-projection.md)
- [The occupation shifts realize the bosonic ladder relations](occupation-ladder-relations.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.2, Eqs. (2.93)–(2.95) and the commutator calculation immediately after them](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2); [§2.4, “Operator Valued Distributions”](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx2) explains smearing in the unregulated notation.
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (3)–(7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), gives the box expansion and Fourier orthogonality. Keeping just the modes in $K$ in that calculation gives the kernel above.
