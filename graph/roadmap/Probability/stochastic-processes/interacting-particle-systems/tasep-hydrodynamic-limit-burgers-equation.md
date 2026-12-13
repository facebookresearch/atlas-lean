# Hydrodynamic limit of ASEP and TASEP to the inviscid Burgers equation

Under Euler space-time scaling $(t/\varepsilon, x/\varepsilon)$, the empirical particle density of 1D ASEP ($p \ne q$) converges in probability to the unique Kruzhkov entropy solution of the inviscid Burgers equation $\partial_t \rho + (p - q)\partial_x(\rho(1 - \rho)) = 0$.

Let $(\eta_t)_{t \ge 0}$ be 1D ASEP with drift $\gamma = p - q \ne 0$. Let $\rho_0 : \mathbb{R} \to [0, 1]$ be measurable, and suppose the initial configurations $\eta_0^\varepsilon$ follow slowly varying product Bernoulli measures with marginals $\mathbb{P}(\eta_0^\varepsilon(x) = 1) = \rho_0(\varepsilon x)$. Then for every $t > 0$ and every test function $\varphi \in C_c(\mathbb{R})$,

$$
\varepsilon \sum_{x \in \mathbb{Z}} \varphi(\varepsilon x)\, \eta_{t/\varepsilon}^\varepsilon(x) \xrightarrow{\mathbb{P}} \int_{\mathbb{R}} \varphi(u)\, \rho(t, u)\, du \qquad (\varepsilon \downarrow 0),
$$

where $\rho(t, u) \in [0, 1]$ is the unique Kruzhkov entropy weak solution to the inviscid Burgers conservation law

$$
\partial_t \rho + (p - q)\, \partial_x\bigl(\rho(1 - \rho)\bigr) = 0, \qquad \rho(0, \cdot) = \rho_0.
$$

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Self-duality and extremal invariant measures of the symmetric exclusion process](sep-duality-and-invariant-measures.md)
- [Extremal invariant measures of one-dimensional ASEP](asep-blocking-measures.md)

## Expansion

Break the hydrodynamic limit into three steps following Rezakhanlou (1991) and Kipnis–Landim:
1. **Microscopic entropy / basic-coupling inequalities:** use the attractive basic coupling of ASEP against product Bernoulli equilibria $\nu_c$ to derive microscopic Kruzhkov inequalities for $|\eta_t(x) - \zeta_t(x)|$.
2. **One-block local equilibrium:** prove that spatial averages over mesoscopic blocks replace the microscopic current $p\eta(x)(1-\eta(x+1)) - q\eta(x+1)(1-\eta(x))$ by $(p - q) \bar{\eta}(1 - \bar{\eta})$.
3. **Uniqueness of Kruzhkov entropy solutions:** identify every subsequential limit with the unique entropy solution of inviscid Burgers.

## Sources

- F. Rezakhanlou, *Hydrodynamic limit for attractive particle systems on $\mathbb{Z}^d$*, Comm. Math. Phys. 140 (1991), 417–448, Theorem 1.1, [Project Euclid](https://projecteuclid.org/euclid.cmp/1104248036).
- H. Rost, *Non-equilibrium behaviour of a many particle process: density profile and local equilibria*, Z. Wahrsch. Verw. Gebiete 58 (1981), 41–53, [Springer](https://doi.org/10.1007/BF00536194).
