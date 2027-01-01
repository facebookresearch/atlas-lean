# Pure-state ensembles of a finite-rank density operator correspond to Parseval frames of its range

Let $H$ be a complex Hilbert space and $\rho$ a positive trace-one operator on $H$ of finite rank $r$; then $r\ge1$. Put $E=\operatorname{ran}\rho$, an $r$-dimensional subspace, and $R=\rho|_E$, a positive definite operator on $E$ with positive square root $R^{1/2}$. Inner products are linear in the second argument. An *ensemble* of $\rho$ is a finite or countable family $(p_i,\psi_i)_{i\in I}$ with $p_i>0$, $\sum_ip_i=1$, $\|\psi_i\|=1$ and $\rho x=\sum_ip_i\langle\psi_i,x\rangle\psi_i$ for every $x\in H$. A *Parseval frame* of $E$ is a finite or countable family $(v_i)$ in $E$ with $\sum_i|\langle v_i,u\rangle|^2=\|u\|^2$ for every $u\in E$.

1. For an ensemble, every $\psi_i$ lies in $E$, the vectors $v_i=\sqrt{p_i}\,R^{-1/2}\psi_i$ form a Parseval frame of $E$ with nonzero members, $p_i=\langle v_i,Rv_i\rangle$, and $I$ has at least $r$ elements.
2. Conversely, for a Parseval frame $(v_i)$ of $E$ with nonzero members, $p_i=\langle v_i,Rv_i\rangle$ and $\psi_i=R^{1/2}v_i/\sqrt{p_i}$ define an ensemble of $\rho$.

The two constructions are inverse to each other. An orthonormal basis of $E$ is a Parseval frame with $r$ members.

## Depends on

- [Density matrices, pure states and reduced states](density-matrices-and-reduced-states.md): density operators and pure states.
- [Trace-class operators on an arbitrary Hilbert space](../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): the trace-one condition.
- [Countable frame in a Hilbert space](../../../Analysis/harmonic-analysis/gabor-frames/hilbert-space-frame.md): Parseval frames.
- [Square root by the continuous functional calculus](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md): the positive square root of $R$.

## Proof depends on

- [Parseval frames of a finite-dimensional space compute Hilbert–Schmidt norms and traces](../../../Analysis/hilbert-spaces/frames-in-hilbert-spaces/parseval-frames-of-a-finite-dimensional-space-compute-hilbert-schmidt-norms-and-traces.md): $\sum_i\|v_i\|^2=r$ and the trace identity.
- [Polarization identity for a real or complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md): the polarized Parseval identity $\sum_i\langle u,v_i\rangle\langle v_i,w\rangle=\langle u,w\rangle$.
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): absolute convergence of $\sum_i\langle v_i,y\rangle v_i$.
- [Orthogonal complement in a Hilbert space](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md): $E^\perp=\ker\rho$ for the self-adjoint $\rho$, and the double complement $(E^\perp)^\perp=E$ of the closed subspace $E$.
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md): $\dim W+\dim W^\perp=\dim E$ for a subspace $W$ of $E$.
- A finite family spans a space of dimension at most its number of members.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
