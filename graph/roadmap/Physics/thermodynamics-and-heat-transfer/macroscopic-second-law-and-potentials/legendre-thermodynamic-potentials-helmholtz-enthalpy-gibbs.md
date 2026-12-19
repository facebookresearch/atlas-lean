# Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy

Taking partial Legendre–Fenchel transforms of the convex internal energy $U(S, V, N)$ with respect to entropy $S$ and volume $V$ defines the Helmholtz free energy $F(T, V, N)$, enthalpy $H(S, P, N)$, and Gibbs free energy $G(T, P, N)$ with exact first-order differential identities.

Let $U(S, V, N)$ be the internal-energy fundamental relation of a simple single-component thermodynamic system on an open convex domain $D \subseteq \mathbb{R} \times (0, \infty)^2$ of states $(S, V, N)$. Assume that $U$ is convex and of class $C^2$ on $D$ and that its Hessian in $(S, V)$, the $2 \times 2$ matrix of second partial derivatives in $S$ and $V$ at fixed $N$, is positive definite at every point of $D$ (so $U$ is strictly convex in $(S, V)$ on each slice of $D$ at fixed $N$). Assume also that the temperature $T = (\partial U/\partial S)_{V,N}$ and the pressure $P = -(\partial U/\partial V)_{S,N}$ are positive on $D$, and let $\mu = (\partial U/\partial N)_{S,V}$ be the chemical potential, so that $U$ obeys the first law $dU = T\,dS - P\,dV + \mu\,dN$.

In the physics sign convention for partial Legendre–Fenchel transforms (taking infima over replaced extensive variables, each over the points of $D$ with the other variables fixed), each potential is defined where its intensive variables are attained by the gradient: $F$ at $(T, V, N)$ with $T = \partial_S U(S, V, N)$ for some $(S, V, N) \in D$, $H$ at $(S, P, N)$ with $-P = \partial_V U(S, V, N)$ for some $(S, V, N) \in D$, and $G$ at $(T, P, N)$ with $(T, -P) = \nabla_{(S,V)} U(S, V, N)$ for some $(S, V, N) \in D$. On the right of each formula, $U$ and its derivatives are evaluated at that point of $D$:

**1. Helmholtz free energy $F(T, V, N)$** (conjugating $S \leftrightarrow T$):

$$
F(T, V, N) = \inf_S \big(U(S, V, N) - T S\big) = U - T S, \qquad dF = -S\,dT - P\,dV + \mu\,dN.
$$

**2. Enthalpy $H(S, P, N)$** (conjugating $V \leftrightarrow -P$):

$$
H(S, P, N) = \inf_V \big(U(S, V, N) + P V\big) = U + P V, \qquad dH = T\,dS + V\,dP + \mu\,dN.
$$

**3. Gibbs free energy $G(T, P, N)$** (conjugating $(S, V) \leftrightarrow (T, -P)$):

$$
G(T, P, N) = \inf_{S, V} \big(U(S, V, N) - T S + P V\big) = U - T S + P V, \qquad dG = -S\,dT + V\,dP + \mu\,dN.
$$

Each infimum is attained at a unique point: where $\partial_S U=T$ for $F$, where $\partial_V U=-P$ for $H$, and where both hold for $G$. At a state $(S,V,N)\in D$, the inverse transforms give $U=\sup_T(F+TS)=\sup_P(H-PV)=\sup_{T,P}(G+TS-PV)$, with each supremum over the domain of its potential at the fixed variables.

## Depends on

- [Equilibrium postulates for the entropy](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/fundamental-relation.md)
- [First law along a differentiable curve of states](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md)
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Gibbs Energy Differential](../../../EarthScience/not-yet-classified/gibbs-energy-differential.md)

## Proof depends on

- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 5, Sections 5.1–5.3, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- R. K. P. Zia, E. F. Redish and S. R. McKay, "Making sense of the Legendre transform", *American Journal of Physics* 77, 614–622 (2009), [doi.org](https://doi.org/10.1119/1.3119512).
