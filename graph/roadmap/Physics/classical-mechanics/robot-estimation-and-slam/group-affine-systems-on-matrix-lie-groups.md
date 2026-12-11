# Group-affine systems on matrix Lie groups

Let `G ⊆ GL(N, ℝ)` be a Lie group modelled on `ℝᵈ`, with matrix Lie-algebra coordinates `Lξ` and a group exponential `expG` whose underlying matrix is the matrix exponential (`h_exp`). Vector-field values and arithmetic are in the ambient matrix space.

1. The dynamics `f`, a matrix `f u χ` for every input `u` and state `χ ∈ G`, are *group affine* when `χ⁻¹ * f u χ ∈ 𝔤` for all `u` and `χ` (tangency to `G`, by left trivialization) and, for all `u` and `χ₁, χ₂ ∈ G`,
   `f u (χ₁ * χ₂) = f u χ₁ * χ₂ + χ₁ * f u χ₂ - χ₁ * f u 1 * χ₂`
   (Barrau and Bonnabel, Section 2.2, Eq. (7)).
2. A trajectory `χ` *solves* `χ̇ = f u χ` for an input path `u` when `χ̇(t) = f (u(t)) (χ(t))` for all `t`, the derivative taken entrywise (Eq. (4)).
3. The *left-invariant error* of states `χ, χhat` is `χ⁻¹ * χhat`, and the *right-invariant error* is `χhat * χ⁻¹` (Eqs. (5) and (6)).
4. Simultaneous left multiplication `(χ, χhat) ↦ (Γχ, Γχhat)` by any `Γ ∈ G` preserves the left-invariant error, and simultaneous right multiplication preserves the right-invariant error.
5. If `f` is group affine and `χ`, `χhat` both solve `χ̇ = f u χ` for the same input path `u`, the errors evolve autonomously: the left-invariant error `η = χ⁻¹ * χhat` solves `η̇ = f u η - f u 1 * η`, and the right-invariant error `η = χhat * χ⁻¹` solves `η̇ = f u η - η * f u 1` (Theorem 1, Eqs. (8) and (9)).

For a model of rigid-motion matrices, see `Domains.Physics.Mechanics.HomogeneousRigidMotions`.

## Remarks

*The source.* Barrau and Bonnabel's Theorem 1 states more: for the dynamics (4), the left-invariant error being state-trajectory independent, the right-invariant error being state-trajectory independent, and condition (7) are equivalent, "Moreover, if one of these conditions is satisfied we have" (8) and (9) (Section 2.2, arXiv:1410.1465v2, pp. 5–6). Only the consequence of (7) is stated here.

## Sources

- A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812, <https://doi.org/10.1109/TAC.2016.2594085>: Section 2.2, equations (4)–(7) and Theorem 1, equations (8) and (9) (arXiv:1410.1465v2, pp. 5–6).
