# Local well-posedness of the dynamic $\Phi^4_3$ model via regularity structures

On $\mathbb{T}^3$ with parabolic scaling $\mathfrak{s} = (2, 1, 1, 1)$ and noise homogeneity $|\Xi| = -\frac{5}{2} - \kappa$ ($\kappa > 0$ small), the
$\Phi^4_3$ regularity structure has the [symbols of negative homogeneity](negative-homogeneity-symbols-of-the-phi4-3-structure.md)
$\Xi, \Psi, \Psi^2, \Psi^3, \Psi^2 X_i, \mathcal{I}(\Psi^3)\Psi, \mathcal{I}(\Psi^3)\Psi^2, \mathcal{I}(\Psi^2)\Psi^2$, where $\Psi := \mathcal{I}(\Xi)$.

**Theorem (Hairer).** Let $\xi$ be space-time white noise and $\xi_\varepsilon$ its mollification at scale $\varepsilon$. With two diverging mass renormalization constants
$c_1^\varepsilon \sim \varepsilon^{-1}$ and $c_2^\varepsilon \sim \log \varepsilon^{-1}$, the BPHZ-renormalized Gaussian models converge in probability as
$\varepsilon \downarrow 0$ to a limit model $\hat{Z}$, and the solutions of

$$(\partial_t - \Delta)\phi_\varepsilon = -\phi_\varepsilon^3 + (3 c_1^\varepsilon - 9 c_2^\varepsilon)\phi_\varepsilon + \xi_\varepsilon$$

converge in probability, locally in time, for every initial condition $\phi_0 \in \mathcal{C}^\alpha(\mathbb{T}^3)$ with $\alpha \in (-\tfrac{2}{3}, -\tfrac{1}{2})$, to a
limit $\phi = \hat{\mathcal{R}} U$ that does not depend on the mollifier.

The convergence is local in time because the limit may in principle blow up in finite time; the constants depend on the mollifier, the limit does not.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the $L^2$ scaling estimates of the Gaussian model criterion for each symbol of negative homogeneity, after the subtraction of $c_1^\varepsilon$ and
  $c_2^\varepsilon$, which give the convergence of the renormalized models (Hairer 2014, Section 10.5, through Theorem 10.7);
- the renormalized equation, obtained from the renormalization group with two parameters for the symbols $\Psi^2$ and $\mathcal{I}(\Psi^2)\Psi^2$;
- the abstract fixed point in a space of modelled distributions with a singularity at time $0$, for initial data in $\mathcal{C}^\alpha$, and its continuity in the
  model.

## Depends on

- [Gaussian model convergence and the BCCH renormalized SPDE theorem](bphz-convergence-and-renormalized-spde-equation.md)
- [Symbols of negative homogeneity in the $\Phi^4_3$ regularity structure](negative-homogeneity-symbols-of-the-phi4-3-structure.md)

## Proof depends on

- [Gaussian model convergence and the BCCH renormalized SPDE theorem](bphz-convergence-and-renormalized-spde-equation.md)
- [Local subcriticality and abstract fixed-point theorem in regularity structures](local-subcriticality-and-abstract-fixed-point-theorem.md)
- [Hairer's Reconstruction Theorem](hairer-reconstruction-theorem.md)
- [Symbols of negative homogeneity in the $\Phi^4_3$ regularity structure](negative-homogeneity-symbols-of-the-phi4-3-structure.md)

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, [Springer](https://doi.org/10.1007/s00222-014-0505-4), Theorem 1.15, Section 9.4 and Section 10.5 (not read; unverified).
- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), [Springer](https://doi.org/10.1007/978-3-030-41556-3), read in the authors' copy at <https://www.hairersoft.com/hairer/notes/RoughPaths.pdf>: Section 1.3, Theorem 1.4 and the paragraph after it, pp. 9–10, for the form of the statement (renormalized
  approximations converge in probability, with constants that depend on the mollifier and a limit that does not, in a space of space-time distributions, with possible
  blow-up in finite time).
