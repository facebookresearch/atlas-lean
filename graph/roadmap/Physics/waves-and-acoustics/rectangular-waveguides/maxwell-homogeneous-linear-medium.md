# Maxwell's equations and propagation of divergence constraints in a homogeneous medium

Let `Ω ⊆ ℝ³` be open, `J ⊆ ℝ` an open interval, and `ε > 0`, `μ > 0`, `σ ≥ 0`
the permittivity, permeability and conductivity. For continuously differentiable
`E, H : Ω × J → ℝ³`, `solvesMaxwell` (the four equations `∇ ⬝ E = 0`,
`∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH`, `∇ ⨯ H = σ E + ε ∂ₜE`) holds if and only if the
macroscopic Maxwell equations with zero free charge and no impressed current hold
for the constitutive fields `D = ε E`, `B = μ H` and conduction current
`J = σ E`: `∇ ⬝ D = 0`, `∇ ⬝ B = 0`, `∇ ⨯ E = -∂ₜB`, `∇ ⨯ H = J + ∂ₜD`.

Moreover, for twice continuously differentiable fields satisfying the two curl
equations on `Ω × J`, taking the divergence gives `∂ₜ(∇ ⬝ H) = 0` and
`ε ∂ₜ(∇ ⬝ E) = -σ ∇ ⬝ E`, so the divergence equations hold for all times in the
interval `J` once they hold at one time.

## Sources

- D. H. Staelin, *Electromagnetics and Applications*, MIT OCW 6.013, Spring 2009, ch. 2, §2.5.1, equations (2.5.1)–(2.5.7) (field equations and constitutive relations): https://ocw.mit.edu/courses/6-013-electromagnetics-and-applications-spring-2009/MIT6_013S09_chap02.pdf
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999, ch. 6 (background).
- D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012, ch. 1 (background).
