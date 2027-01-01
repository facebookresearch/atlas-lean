# Group-affine systems on matrix Lie groups

Let `G ⊆ GL(N, ℝ)` be a Lie group
modelled on `ℝᵈ`, with matrix Lie-algebra coordinates `Lξ` and a group exponential `expG`
whose underlying matrix is the matrix exponential (`h_exp`). There are a group-affinity
predicate, a controlled-trajectory predicate, and left/right estimation-error maps with:

1. `isGroupAffine f` exactly when `f` takes values in the tangent spaces of `G` and,
   for every input `u` and states `χ₁, χ₂`,
   `f u (χ₁ * χ₂) = f u χ₁ * χ₂ + χ₁ * f u χ₂ - χ₁ * f u 1 * χ₂`,
   with vector-field values and arithmetic in the ambient matrix space. Tangency is
   expressed by left trivialization: `χ⁻¹ * f u χ ∈ 𝔤`.
2. `isSolution f u χ` exactly when `χ̇(t) = f (u(t)) (χ(t))`. The derivative is stated
   entrywise, equivalently to the matrix derivative in finite dimension.
3. `leftError χ χhat = χ⁻¹ * χhat` and `rightError χ χhat = χhat * χ⁻¹`.
4. Simultaneous left multiplication by any constant `Γ` preserves `leftError`, and
   simultaneous right multiplication preserves `rightError`. These identities apply to
   arbitrary states, hence pointwise to arbitrary true and estimated trajectories,
   independently of group-affinity or the trajectory equation.

The supplied Lie-algebra coordinates and exponential are setup data; no error-dynamics
claim is made. For a model of rigid-motion matrices, see
`Domains.Physics.Mechanics.HomogeneousRigidMotions`.

## Remarks

*The source.* Barrau and Bonnabel's Theorem 1 goes further than the definitions above. For the dynamics `χ̇ = f u χ`, the left-invariant error being state-trajectory independent, the right-invariant error being state-trajectory independent, and the group-affine condition of item 1 are equivalent, and each of them implies the error equations (8) and (9) (Section 2.2, arXiv:1410.1465v2, pp. 5–6).

*Evolution of the errors.* The consequence of group affinity is a separate open statement in Lean, `WantedExt.Physics.groupAffineSystems_error_evolution`: if `f` is group affine and `χ`, `χhat` both solve `χ̇ = f u χ` for the same input path `u`, the left-invariant error `η = χ⁻¹ * χhat` solves `η̇ = f u η - f u 1 * η`, and the right-invariant error `η = χhat * χ⁻¹` solves `η̇ = f u η - η * f u 1`.

## Sources

- A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812, <https://doi.org/10.1109/TAC.2016.2594085>: Section 2.2, equations (4)–(7) and Theorem 1, equations (8) and (9) (arXiv:1410.1465v2, pp. 5–6).
