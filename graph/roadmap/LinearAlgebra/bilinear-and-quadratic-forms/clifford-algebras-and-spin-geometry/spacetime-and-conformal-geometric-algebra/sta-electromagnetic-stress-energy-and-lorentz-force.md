# Electromagnetic stress-energy tensor and Lorentz force in Spacetime Algebra

In Spacetime Algebra, the electromagnetic stress-energy tensor takes the compact sandwich form $T(a) = -\frac{1}{2} F a F$, which is symmetric, traceless, yields the field energy density and Poynting flux, and has divergence equal to minus the covariant Lorentz force density.

Let $U \subseteq \mathbb{R}^{1, 3}$ be open and let $F = \mathbf{E} + I \mathbf{B} : U \to C\ell^{(2)}(1, 3)$ be a $C^1$ electromagnetic bivector field solving $\nabla F = J$ (with Heaviside–Lorentz units $c = \varepsilon_0 = \mu_0 = 1$). Define the linear map $T : \mathbb{R}^{1, 3} \to \mathbb{R}^{1, 3}$ at each spacetime point by

$$
T(a) = -\frac{1}{2}\, F\, a\, F \qquad (a \in \mathbb{R}^{1, 3}).
$$

Then:

1. **Vector-valuedness, symmetry, and tracelessness:** Because $\tilde{F} = -F$, $\widetilde{T(a)} = T(a)$ and $T(a)$ is purely of grade $1$ (a spacetime vector). For all $a, b \in \mathbb{R}^{1, 3}$, $T(a) \cdot b = a \cdot T(b)$, and the metric trace vanishes identically: $\sum_{\mu=0}^3 \gamma^\mu \cdot T(\gamma_\mu) = 0$.
2. **Energy density and Poynting vector:** Evaluating on the inertial frame vector $\gamma_0$ gives

$$
T(\gamma_0) = \frac{1}{2}\bigl(\|\mathbf{E}\|^2 + \|\mathbf{B}\|^2\bigr)\gamma_0 + \sum_{k=1}^3 (\mathbf{E} \times \mathbf{B})_k\, \gamma_k,
$$

yielding the electromagnetic energy density $u = T(\gamma_0) \cdot \gamma_0 = \frac{1}{2}(\|\mathbf{E}\|^2 + \|\mathbf{B}\|^2) \ge 0$ and the Poynting energy-flux vector $\mathbf{S} = \mathbf{E} \times \mathbf{B}$.

3. **Energy-momentum conservation and Lorentz force:** Taking the adjoint divergence $\dot{T}(\dot{\nabla}) = \sum_{\mu=0}^3 \partial_\mu T(\gamma^\mu)$ and using $\nabla F = J$ (together with $\tilde{F} = -F$ and $\tilde{J} = J$, so $\dot{F}\dot{\nabla} = -\widetilde{\nabla F} = -J$) gives

$$
\dot{T}(\dot{\nabla}) = -\frac{1}{2}\bigl(\dot{F}\dot{\nabla} F + F \nabla F\bigr) = -\frac{1}{2}\bigl(-J F + F J\bigr) = J \lrcorner F = -f_{\mathrm{Lorentz}},
$$

where the covariant Lorentz force $4$-density is $f_{\mathrm{Lorentz}} = F \llcorner J = \frac{1}{2}(F J - J F) = -J \lrcorner F = (\mathbf{E} \cdot \mathbf{J})\gamma_0 + \sum_{k=1}^3 (\rho \mathbf{E} + \mathbf{J} \times \mathbf{B})_k \gamma_k$ (in particular $\dot{T}(\dot{\nabla}) = 0$ in source-free regions $J = 0$).

## Depends on

- [Observer split, tensor components and Lorentz invariants of the Faraday bivector](faraday-bivector-split-and-invariants.md)
- [Hestenes unified Maxwell equation in Spacetime Algebra](hestenes-unified-maxwell-equation.md)

## Proof depends on

- [Hestenes unified Maxwell equation in Spacetime Algebra](hestenes-unified-maxwell-equation.md)

## Sources

- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 7, §7.2 (p. 235).
- D. Hestenes, [*Space-Time Algebra*](https://doi.org/10.1007/978-3-319-18413-5), 2nd ed., Birkhäuser / Springer, 2015, Ch. 2 (Electrodynamics).
