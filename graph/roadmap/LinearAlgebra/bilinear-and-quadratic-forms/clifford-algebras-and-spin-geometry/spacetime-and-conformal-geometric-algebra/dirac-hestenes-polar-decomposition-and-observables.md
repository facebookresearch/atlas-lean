# Polar decomposition and bilinear observables of Dirac–Hestenes spinors

Every regular even Spacetime Algebra spinor ($\psi\tilde{\psi} \ne 0$) factors uniquely into a positive amplitude, a pseudoscalar Yvon–Takabayasi phase, and a Lorentz rotor, directly expressing the conserved Dirac current and spin observables as rotated frame elements.

Let $\psi \in C\ell^+(1, 3)$ be an even multivector representing a Dirac spinor $\Psi = \Phi(\psi) \in \mathbb{C}^4$. Because $\psi$ is even, $\psi \tilde{\psi}$ is invariant under reversion and therefore contains only scalar and pseudoscalar grades: $\psi \tilde{\psi} = \sigma + I \omega$ with $\sigma, \omega \in \mathbb{R}$.

1. **Canonical polar decomposition:** Whenever $\psi \tilde{\psi} \ne 0$ (i.e. $\rho = \sqrt{\sigma^2 + \omega^2} > 0$, covering Lounesto's regular spinor classes 1–3, excluding singular spinors such as Weyl dipoles, flag-dipoles, and flagpoles), there exist a unique positive density $\rho > 0$, a unique **Yvon–Takabayasi angle** $\beta \in [0, 2\pi)$ defined by $\sigma + I\omega = \rho e^{I\beta}$, and a unique Lorentz rotor $R \in \mathrm{Spin}^+(1, 3)$ such that

$$
\psi = \rho^{1/2}\, e^{I \beta / 2}\, R, \qquad R \tilde{R} = 1.
$$

2. **Bilinear covariants as rotated frame multivectors:** For any $\psi \in C\ell^+(1, 3)$ (including singular spinors with $\psi\tilde{\psi} = 0$), the sandwich products with the fixed reference frame yield the standard Dirac bilinear covariants directly:
   - **Dirac probability current:** $J = \psi \gamma_0 \tilde{\psi} \in \mathbb{R}^{1, 3}$ (equals $\rho R \gamma_0 \tilde{R}$ when $\rho > 0$), with future-nonnegative time component $J \cdot \gamma_0 = \|\Psi\|_{\mathbb{C}^4}^2 \ge 0$ and causal norm $J^2 = \rho^2 \ge 0$;
   - **Spin vector and spin bivector:** $s = \frac{1}{2} \psi \gamma_3 \tilde{\psi} \in \mathbb{R}^{1, 3}$ (orthogonal to $J$: $J \cdot s = 0$) and $S = \frac{1}{2} \psi I \sigma_3 \tilde{\psi} \in C\ell^{(2)}(1, 3)$.
3. **Current conservation:** If $\psi : U \to C\ell^+(1, 3)$ is a $C^1$ solution of the Dirac–Hestenes equation $\nabla \psi I \sigma_3 - e A \psi = m \psi \gamma_0$, then $\nabla \cdot J = 0$ identically on $U$.

## Depends on

- [Dirac–Hestenes equation in the even Spacetime Algebra](dirac-hestenes-equation-in-even-sta.md)
- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)

## Proof depends on

- [Dirac–Hestenes equation in the even Spacetime Algebra](dirac-hestenes-equation-in-even-sta.md)
- [Versors, rotors, and grade-preserving sandwich automorphisms](../geometric-algebra-and-calculus/versors-rotors-and-sandwich-action.md)

## Sources

- D. Hestenes, [*Real spinor fields*](https://doi.org/10.1063/1.1705279), Journal of Mathematical Physics 8 (1967), 798–808.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 8, §§8.2–8.3 (pp. 278–287).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 10 (pp. 135–151), Ch. 11 (pp. 152–161), and Ch. 12 (pp. 162–173).
