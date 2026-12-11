# Hestenes electromagnetic bivector and Lorentz invariants

In Spacetime Algebra $C\ell(1, 3)$, the electric and magnetic fields unite into a single coordinate-free bivector $F = \mathbf{E} + I\mathbf{B}$ whose Lorentz transformation is a rotor sandwich product and whose square encodes both classical Lorentz invariants.

Let $U \subseteq \mathbb{R}^{1, 3}$ be an open set in Minkowski space, and work in Heaviside–Lorentz natural units ($c = \varepsilon_0 = \mu_0 = 1$) in Spacetime Algebra $C\ell(1, 3)$ with inertial observer $\gamma_0$, relative basis $\sigma_k = \gamma_k \gamma_0$, and pseudoscalar $I = \gamma_0 \gamma_1 \gamma_2 \gamma_3$.

1. **Electromagnetic bivector:** Given relative $3$-vector electric and magnetic fields $\mathbf{E} = \sum_{k=1}^3 E_k \sigma_k$ and $\mathbf{B} = \sum_{k=1}^3 B_k \sigma_k$, the **Hestenes electromagnetic bivector** (Faraday bivector) is the grade-$2$ field

$$
F = \mathbf{E} + I \mathbf{B} \in C\ell^{(2)}(1, 3) \subset C\ell^+(1, 3),
$$

whose components $F_{\mu\nu} = (F \cdot \gamma_\nu) \cdot \gamma_\mu$ coincide with the antisymmetric Faraday field-strength tensor (with $\mathbf{E} = \frac{1}{2}(F - \gamma_0 F \gamma_0)$ and $I \mathbf{B} = \frac{1}{2}(F + \gamma_0 F \gamma_0)$).

2. **Lorentz covariance:** Under a proper orthochronous Lorentz transformation represented by a rotor $R \in \mathrm{Spin}^+(1, 3)$, the field transforms covariantly as $F' = R F \tilde{R}$, unifying spatial rotations and boosts of $\mathbf{E}$ and $\mathbf{B}$ into a single algebraic operation.
3. **Lorentz invariants from $F^2$:** Because $I$ commutes with $\mathbf{E}$ and $\mathbf{B}$ and $I^2 = -1$, the geometric square of $F$ contains only scalar and pseudoscalar parts:

$$
F^2 = \bigl(\|\mathbf{E}\|^2 - \|\mathbf{B}\|^2\bigr) + 2 I (\mathbf{E} \cdot \mathbf{B}),
$$

which is invariant under $F \mapsto R F \tilde{R}$ (since $R$ commutes with scalars and $I$) and simultaneously yields the two independent algebraic Lorentz invariants of the electromagnetic field.

## Depends on

- [Spacetime Algebra Cl(1, 3) and the relative spacetime split](spacetime-algebra-and-relative-spacetime-split.md)
- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)

## Proof depends on

- [Spacetime Algebra Cl(1, 3) and the relative spacetime split](spacetime-algebra-and-relative-spacetime-split.md)
- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)

## Sources

- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 7, §7.1 (p. 229).
- D. Hestenes, [*Space-Time Algebra*](https://doi.org/10.1007/978-3-319-18413-5), 2nd ed., Birkhäuser / Springer, 2015, Ch. 2 (Electrodynamics).
