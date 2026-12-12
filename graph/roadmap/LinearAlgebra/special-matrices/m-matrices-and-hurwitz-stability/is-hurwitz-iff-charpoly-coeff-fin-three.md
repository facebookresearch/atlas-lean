# Routh–Hurwitz test for a real `3 × 3` matrix

Write the characteristic polynomial of a
real `3 × 3` matrix `A` as `λ³ + Ψ₁ λ² + Ψ₂ λ + Ψ₃`. Then `A` is Hurwitz (every complex eigenvalue
has negative real part) if and only if `Ψ₁ > 0`, `Ψ₃ > 0` and `Ψ₃ < Ψ₁ Ψ₂`.

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems*, 2nd ed., Princeton University Press, 2021; numbering of the authors' electronic edition v3.1.5 (2020-07-24) (the version read): §2.2, p. 2-10, condition (2.18), for the polynomial, which also lists `Ψ₂ > 0`, implied by the other conditions; derived here for the matrix from `MetaMathlibExt.routhHurwitzCubic_iff` and `Matrix.charpoly_fin_three`.
