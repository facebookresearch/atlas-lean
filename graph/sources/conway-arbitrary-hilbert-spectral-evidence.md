# Conway evidence for arbitrary-Hilbert spectral calculus

This note supports the [arbitrary-Hilbert spectral-resolution statement](../roadmap/Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md).
It uses John B. Conway, *A Course in Functional Analysis*, second edition,
Springer, 1990, Graduate Texts in Mathematics 96, Chapter X, §4.
Theorem 4.11 gives the unique spectral measure of a closed densely defined
normal operator on Borel subsets of the complex plane, without a
separability hypothesis.

Theorem 4.7 supplies the maximal square-integral domain and vector norm
identity. Theorem 4.10(a) identifies the adjoint integral with the
complex-conjugate symbol; part (d) identifies the adjoint square with the
integral of the squared absolute value. These are the calculus clauses
used in the following deductions.

## Real and nonnegative support

For self-adjoint \(A\), the integrals of \(z\) and \(\bar z\) agree on
\(D(A)\). The norm identity gives

\[
 \int_{\mathbb C}|z-\bar z|^2\,d\mu_x(z)=0,\qquad x\in D(A).
\]

The spectral projection outside the real axis vanishes on this dense
domain and, being bounded, vanishes on the Hilbert space. Restricting the
measure gives a projection-valued measure on Borel subsets of \(\mathbb R\).

If \(A\) is nonnegative, test its quadratic inequality on vectors projected
into \([-n,-1/n]\), for \(n\ge1\). Bounded spectral support places these
vectors in \(D(A)\). The negative integral forces each such projection to
vanish. Their union shows that the measure is supported on \([0,\infty)\).

## Nonnegative square root

Let

\[
 B=\int_{\mathbb R}\sqrt{\max(t,0)}\,dP(t).
\]

The real-symbol adjoint law makes \(B\) self-adjoint, and its coefficient
integral is nonnegative. The adjoint-square law gives \(B^2=A\), with the
domain supplied by the same square-integrability formula. If another
nonnegative self-adjoint \(S\) satisfies

\[
 S^2=A,
\]

push its spectral measure forward by \(t\mapsto t^2\). Spectral uniqueness
and composition with \(\sqrt{\cdot}\) on \([0,\infty)\) then recover \(S=B\).

The real support, nonnegative support and square-root conclusions are
deductions from the cited passages, not a claim that Conway prints a
separate named unbounded square-root theorem. They include the zero
Hilbert space.
