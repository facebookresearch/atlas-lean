# Convexity, concavity and thermodynamic stability inequalities

Convexity of internal energy $U(S, V, N)$ in $(S, V)$ forces $F(T, V, N)$ to be concave in $T$ and convex in $V$, $H(S, P, N)$ convex in $S$ and concave in $P$, $G(T, P, N)$ jointly concave in $(T, P)$, and establishes the stability inequalities $C_V \ge 0$, $\kappa_T \ge 0$, $C_P \ge C_V$, and $\kappa_T \ge \kappa_S$.

**Theorem.** Let $U(S, V, N)$ be a $C^2$ internal energy at fixed $N > 0$ that is jointly convex in $(S, V)$ with $T = (\partial U/\partial S)_V > 0$ and $V > 0$, and let $F(T, V, N)$, $H(S, P, N)$, and $G(T, P, N)$ be its Legendre thermodynamic potentials (assumed $C^2$ on open domains of $(T, V)$, $(S, P)$, and $(T, P)$ respectively). Define the response functions

$$
C_V = T\left(\frac{\partial S}{\partial T}\right)_V, \quad C_P = T\left(\frac{\partial S}{\partial T}\right)_P, \quad \kappa_T = -\frac{1}{V}\left(\frac{\partial V}{\partial P}\right)_T, \quad \kappa_S = -\frac{1}{V}\left(\frac{\partial V}{\partial P}\right)_S.
$$

**1. Curvature of Legendre potentials.** At fixed $N$:

- $F(T, V, N)$ is **concave** in $T$ and **convex** in $V$;
- $H(S, P, N)$ is **convex** in $S$ and **concave** in $P$;
- $G(T, P, N)$ is **jointly concave** in $(T, P)$.

**2. Thermal and mechanical stability.** From $\partial_{TT} F = -C_V/T \le 0$, $\partial_{TT} G = -C_P/T \le 0$, $\partial_{PP} G = -V\kappa_T \le 0$, and $\partial_{PP} H = -V\kappa_S \le 0$, every stable equilibrium state satisfies

$$
C_V \ge 0, \qquad C_P \ge 0, \qquad \kappa_T \ge 0, \qquad \kappa_S \ge 0.
$$

**3. Le Chatelier–Braun ordering.** When $C_P > 0$ and $\kappa_T > 0$, joint concavity of $G(T, P)$ gives a positive-semidefinite negative Hessian $(-\nabla^2_{(T,P)} G \succeq 0)$, whose nonnegative determinant $(V/T)(C_P\kappa_T - TV\alpha_P^2) \ge 0$ guarantees $C_V \ge 0$ and $\kappa_S \ge 0$, while $C_P - C_V = TV\alpha_P^2/\kappa_T \ge 0$ and $\kappa_T - \kappa_S = TV\alpha_P^2/C_P \ge 0$ yield

$$
C_P \ge C_V \ge 0, \qquad \kappa_T \ge \kappa_S \ge 0.
$$

## Context

Translates the second-law convexity postulate directly into universal sign and ordering constraints on experimental heat capacities and compressibilities.

## Depends on

- [Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy](legendre-thermodynamic-potentials-helmholtz-enthalpy-gibbs.md)
- [Equilibrium postulates for the entropy](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/fundamental-relation.md)

## Proof depends on

- [Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy](legendre-thermodynamic-potentials-helmholtz-enthalpy-gibbs.md)
- [Mayer heat-capacity difference and compressibility-ratio identities](mayer-heat-capacity-difference-and-compressibility-ratio.md)

## Expansion

As a pointwise infimum of affine functions of $T$, $F(T, V) = \inf_S(U(S, V) - TS)$ is automatically concave in $T$; as the infimum over $S$ of the jointly convex function $(S, V) \mapsto U(S, V) - TS$, $F$ is convex in $V$. Identically, $G(T, P) = \inf_{S, V}(U(S, V) - TS + PV)$ is an infimum of affine functions of $(T, P)$, hence jointly concave in $(T, P)$. Computing its $2\times 2$ Hessian entries $\partial_{TT}G = -C_P/T$, $\partial_{PP}G = -V\kappa_T$, and $\partial_{TP}G = V\alpha_P$ gives $\det(-\nabla^2 G) = (V/T)(C_P\kappa_T - TV\alpha_P^2) \ge 0$; dividing by $\kappa_T > 0$ and $C_P > 0$ proves $C_V = C_P - TV\alpha_P^2/\kappa_T \ge 0$ and $\kappa_S = \kappa_T - TV\alpha_P^2/C_P \ge 0$, with $C_P \ge C_V$ and $\kappa_T \ge \kappa_S$ following directly from $TV\alpha_P^2 \ge 0$.

## Sources

- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 8, Sections 8.1–8.4, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- A. S. Wightman, "Convexity and the notion of equilibrium state in thermodynamics and statistical mechanics", in R. B. Israel, *Convexity in the Theory of Lattice Gases* (Princeton University Press, 1979), pp. ix–lxxxv.
