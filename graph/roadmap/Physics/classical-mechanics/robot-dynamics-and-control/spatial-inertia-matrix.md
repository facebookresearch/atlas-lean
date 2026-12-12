# Spatial inertia matrix

For a rigid body of mass `m` and rotational inertia tensor
`I : Matrix (Fin 3) (Fin 3) ℝ` expressed in a body frame `{b}` whose origin is the center of mass,
the `6 × 6` spatial inertia matrix in `{b}` is the block-diagonal matrix
`𝒢_b = [[I, 0], [0, m • 1]]`. Rows and columns are indexed by `Fin 3 ⊕ Fin 3`: the left summand
carries the angular components and the right summand the linear ones, so a body twist
`𝒱_b = (ω_b, v_b)` is the vector `Sum.elim ω_b v_b`.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press (2017), §8.2.2, Eqs. (8.32)–(8.33); R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press (1994), Chapter 4, §4.2.2, pp. 160–164.
