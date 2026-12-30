# Alternating directions of one-dimensional band functions

Let $L=-\tfrac12\,d^2/dx^2+V$ on the line with a smooth real potential of period $a>0$. Let $E_n(k)$, $n=1,2,\ldots$, be the ordered eigenvalues, counted with multiplicity, of the cell problem on $(0,a)$ with $u(a)=e^{ika}u(0)$ and $u'(a)=e^{ika}u'(0)$. On $0<k<\pi/a$, odd-indexed $E_n$ increase and even-indexed $E_n$ decrease. For consecutive bands one has

$$\max_{0\le k\le\pi/a} E_n(k)\ \le\ \min_{0\le k\le\pi/a} E_{n+1}(k).$$

Equality allows the two bands to touch; a strict inequality gives an open gap. The assertion does not imply that an open gap occurs.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../periodic-schrodinger-floquet-monodromy.md): the one-period transfer matrix acts on both the value and the derivative. They acquire the same phase in the cell eigenproblem.

## Proof depends on

- [Spectral bands from quasiperiodic cell operators](spectral-bands-from-quasiperiodic-cell-operators.md): a band is the range of a single ordered cell eigenvalue over quasimomentum. The one-dimensional assertion compares the upper endpoint of one range with the lower endpoint of the next. Complex conjugation for real $V$ takes the $k$-cell problem to the $-k$ problem, preserving eigenvalues with multiplicities. Together with $2\pi/a$ periodicity this accounts for the full range using $[0,\pi/a]$.
- [One-dimensional Bloch–Floquet theorem and band criterion](../bloch-floquet-theorem-one-dimensional.md): the two ends of the reduced quasimomentum interval have periodic and antiperiodic phases, and the allowed-energy relation uses the full trace $2\cos(ka)$. This identifies the boundary phases but not the parity of the ordered eigenvalue branches.
- [Periodic and antiperiodic edges of Hill bands](periodic-and-antiperiodic-edges-of-hill-bands.md): the two lists are $P_n=E_n(0)$ and $A_n=E_n(\pi/a)$. The ordering pairs their entries by index, including repetitions at touching bands, and gives the direction of the trace on each interval.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=396), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.8(a), (13.4.12), p. 386. The parity uses one-based eigenvalue indexing. Ivrii states the monotonicity and ordering here without deriving them from the cell decomposition.
- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=396), University of Toronto APM346, 7 June 2021 snapshot (PDF © 2026), (4.B.12), p. 172, for the phase convention; (13.4.5), p. 384, and Example 13.4.8(a), pp. 385–386, through (13.4.12), for the cell operator, odd and even directions and weak inequality.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=190), AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version, §5.6, (5.113)–(5.114), p. 176, Corollary 5.31, Lemma 5.32 and the discussion leading to Theorem 5.33, (5.127)–(5.130), pp. 178–180, for the half-trace convention, its monotone intervals and the two lists of band edges.
- Mathlib, [`Real.strictAntiOn_cos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L592-L593), for strict decrease of cosine on $[0,\pi]$.
