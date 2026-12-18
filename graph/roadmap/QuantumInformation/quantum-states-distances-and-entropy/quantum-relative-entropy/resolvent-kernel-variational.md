# Resolvent Kernel variational

For positive semidefinite complex matrices `ρ, σ` and real `t > 0`, the resolvent
objective attains its maximum, `resolventKernel ρ σ t`.
In arbitrary orthonormal eigenbases `u`, `v` of `ρ`, `σ`, the matrix units `vᵢ uⱼᴴ`
form a Hilbert–Schmidt orthonormal basis diagonalizing `L_σ + t R_ρ`. Their coefficients
in `ρ` vanish on zero eigenvalues of this operator, and the kernel is the double sum
of squared coefficients divided by `μᵢ + t λⱼ`. Real division assigns zero to every
zero-denominator term. For positive definite `σ`, the operator is a linear equivalence;
its inverse applied to `ρ` attains the maximum, whose value is `Tr (ρ A⁻¹(ρ))`.

The finite index type expresses the finite-dimensional matrix setting of the source;
no trace normalization or nonemptiness of the index type is required.

## Sources

- M. B. Ruskai, "Another short and elementary proof of strong subadditivity of quantum entropy", Reports on Mathematical Physics 60(1):1–12 (2007), Section 2.1, Section 2.2, statement (II), and Section 2.4, equations (16)–(17). These sections give the left and right multiplication operators, the inverse quadratic form and the completion of the square. They do not give the singular-case attainment and double-sum formula in the eigenbasis form stated here.
