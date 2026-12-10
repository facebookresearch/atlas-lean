# Hestenes unified Maxwell equation in Spacetime Algebra

In Spacetime Algebra $C\ell(1, 3)$, all four classical Maxwell equations in vacuum collapse into the single multivector equation $\nabla F = J$, from which charge conservation and the electromagnetic wave equation follow algebraically.

Let $U \subseteq \mathbb{R}^{1, 3}$ be open, let $\mathbf{E}, \mathbf{B} : U \to \mathbb{R}^3$ be $C^1$ electric and magnetic fields, let $\rho : U \to \mathbb{R}$ and $\mathbf{J} : U \to \mathbb{R}^3$ be continuous charge and current densities, and work in Heaviside–Lorentz natural units ($c = \varepsilon_0 = \mu_0 = 1$). Form the spacetime vector derivative $\nabla = \gamma^\mu \partial_\mu = \gamma_0 \partial_t - \sum_{k=1}^3 \gamma_k \partial_k$, the electromagnetic bivector $F = \mathbf{E} + I \mathbf{B}$, and the $4$-current vector $J = \rho \gamma_0 + \sum_{k=1}^3 J_k \gamma_k$ (so that $\gamma_0 \nabla = \partial_t + \boldsymbol{\nabla}$ and $\gamma_0 J = \rho - \mathbf{J}$, where $\boldsymbol{\nabla} = \sum_{k=1}^3 \sigma_k \partial_k$).

**Theorem (Unified Maxwell equation; Hestenes 1966).** The single Spacetime Algebra equation

$$
\nabla F = J
$$

is algebraically equivalent to the full system of four classical Maxwell equations:

$$
\boldsymbol{\nabla} \cdot \mathbf{E} = \rho, \qquad \boldsymbol{\nabla} \times \mathbf{B} - \partial_t \mathbf{E} = \mathbf{J}, \qquad \boldsymbol{\nabla} \times \mathbf{E} + \partial_t \mathbf{B} = 0, \qquad \boldsymbol{\nabla} \cdot \mathbf{B} = 0.
$$

Separating $\nabla F = \nabla \lrcorner F + \nabla \wedge F = J$ by grades in $C\ell(1, 3)$ gives the inhomogeneous pair $\nabla \lrcorner F = J$ (grade $1$) and the homogeneous pair $\nabla \wedge F = 0$ (grade $3$). Moreover, for $C^2$ fields, applying $\nabla$ a second time yields the **wave equation** $\square F = \nabla^2 F = \nabla J$ and, by taking the scalar part (since $\nabla^2$ preserves grade $2$), **charge conservation**:

$$
\nabla \cdot J = \partial_t \rho + \boldsymbol{\nabla} \cdot \mathbf{J} = \langle \nabla J \rangle_0 = \langle \nabla^2 F \rangle_0 = 0.
$$

## Depends on

- [Hestenes electromagnetic bivector and Lorentz invariants](electromagnetic-bivector-and-lorentz-invariants.md)
- [Vector derivative and multivector differential identities](../geometric-algebra-and-calculus/vector-derivative-and-multivector-differential-identities.md)
- [Maxwell's equations in a homogeneous linear medium](../../../../Physics/waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Proof depends on

- [Hestenes electromagnetic bivector and Lorentz invariants](electromagnetic-bivector-and-lorentz-invariants.md)
- [Vector derivative and multivector differential identities](../geometric-algebra-and-calculus/vector-derivative-and-multivector-differential-identities.md)
- [Maxwell's equations in a homogeneous linear medium](../../../../Physics/waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Sources

- D. Hestenes, [*Space-Time Algebra*](https://doi.org/10.1007/978-3-319-18413-5), 2nd ed., Birkhäuser / Springer, 2015 (1st ed. 1966), Ch. 2 (Electrodynamics).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 7, §7.1 (p. 229).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 8 (pp. 100–117).
