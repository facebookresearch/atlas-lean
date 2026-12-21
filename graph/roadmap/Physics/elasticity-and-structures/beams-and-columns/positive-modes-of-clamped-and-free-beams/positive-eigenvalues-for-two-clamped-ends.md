# Positive eigenvalues for two clamped ends

For the beam clamped at $x=0$ and $x=L$, a number $\lambda=k^4$ with $k>0$ is a spatial eigenvalue if and only if

$$\cosh(kL)\cos(kL)=1.$$

In the left-clamped profile, with $z=kL$, the coefficients $(A,B)\ne(0,0)$ must satisfy both right-end equations

$$\begin{aligned} (\cosh z-\cos z)A+(\sinh z-\sin z)B&=0,\\ (\sinh z+\sin z)A+(\cosh z-\cos z)B&=0.\end{aligned}$$

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Mode Family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Proof depends on

- [Positive-parameter profiles at a left beam end](positive-parameter-profiles-at-a-left-beam-end.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [A singular real 2 × 2 matrix has exactly the eigenvalues 0 and tr M](../../../../Analysis/partial-differential-equations/bifurcation-of-turing-pattern-branches/exists-eigenvector-iff-of-det-eq-zero.md): a singular real two-by-two boundary matrix has a nonzero null vector; its real or imaginary part supplies a real one.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=149), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Example 4.2.8, (4.2.41)–(4.2.42), (4.2.44)–(4.2.45) and the two right-end equations on p. 138, giving (4.2.46) on p. 139.
- Pinned Mathlib: [Matrix.exists_mulVec_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLinearEquiv.lean#L159 "Matrix.exists_mulVec_eq_zero_iff") gives the null-vector test for the boundary matrix, not the beam eigenvalue formula.
