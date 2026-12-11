# Alternating directions of one-dimensional band functions

Let $L=-\tfrac12\,d^2/dx^2+V$ on the line with a smooth real potential of period $a>0$. Let $E_n(k)$, $n=1,2,\ldots$, be the ordered eigenvalues, counted with multiplicity, of the cell problem on $(0,a)$ with $u(a)=e^{ika}u(0)$ and $u'(a)=e^{ika}u'(0)$. On $0<k<\pi/a$, odd-indexed $E_n$ increase and even-indexed $E_n$ decrease. For consecutive bands one has

$$\max_{0\le k\le\pi/a} E_n(k)\ \le\ \min_{0\le k\le\pi/a} E_{n+1}(k).$$

Equality allows the two bands to touch; a strict inequality gives an open gap. For instance, the claim does not require every gap of every periodic potential to open.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../periodic-schrodinger-floquet-monodromy.md): the one-period transfer matrix acts on both the value and the derivative. They acquire the same phase in the cell eigenproblem.

## Proof depends on

- [Spectral bands from quasiperiodic cell operators](spectral-bands-from-quasiperiodic-cell-operators.md): a band is the range of a single ordered cell eigenvalue over quasimomentum. The one-dimensional assertion compares the upper endpoint of one range with the lower endpoint of the next. Complex conjugation for real $V$ takes the $k$-cell problem to the $-k$ problem, preserving eigenvalues with multiplicities. Together with $2\pi/a$ periodicity this accounts for the full range using $[0,\pi/a]$.
- [One-dimensional Bloch–Floquet theorem and band criterion](../bloch-floquet-theorem-one-dimensional.md): the two ends of the reduced quasimomentum interval have periodic and antiperiodic phases, and the allowed-energy relation uses the full trace $2\cos(ka)$. This identifies the boundary phases but not the parity of the ordered eigenvalue branches.

## Expansion

Attach the one-dimensional Hill eigenvalue ordering that assigns the periodic and antiperiodic endpoints to successive numbered branches and yields the alternating monotonicity and weak interband inequality in Example 13.4.8(a), (13.4.12), p. 386.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=396), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.8(a), (13.4.12), p. 386. The parity uses one-based eigenvalue indexing. Ivrii states the monotonicity and ordering here without deriving them from the cell decomposition.
