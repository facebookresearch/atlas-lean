# Brownian rough path, Wong–Zakai approximation, and the Itô–Lyons SDE bridge

Enhancing $d$-dimensional Brownian motion with its Stratonovich iterated integrals (equivalently, Lévy area) produces almost surely a geometric $p$-rough path ($2 < p < 3$), so Stratonovich SDE solutions depend continuously on the enhanced path and agree with piecewise-linear Wong–Zakai limits.

Let $B = (B^1, \dots, B^d)$ be a standard $d$-dimensional Brownian motion on $[0, T]$ ($T > 0$), and define for $0 \le s \le t \le T$ the level-two Stratonovich enhancement

$$
\mathbb{B}_{s,t}^{\mathrm{Strat}, ij} := \int_s^t (B_r^i - B_s^i) \circ dB_r^j = \int_s^t (B_r^i - B_s^i)\, dB_r^j + \frac{1}{2}\delta_{ij}(t - s),
$$

whose antisymmetric part is Brownian Lévy area. Fix $\alpha \in (1/3, 1/2)$ (equivalently $p = 1/\alpha \in (2, 3)$) and let $V = (V_1, \dots, V_d) : \mathbb{R}^e \to \mathbb{R}^{e \times d}$ be vector fields of class $C_b^3$. Then:

1. **Geometric rough-path enhancement:** almost surely, $\mathbf{B}^{\mathrm{Strat}} = (B, \mathbb{B}^{\mathrm{Strat}})$ is a geometric $\alpha$-Hölder (and hence $p$-variation) rough path, obtained as the limit in $\alpha$-Hölder rough-path metric of the lifted dyadic piecewise-linear approximations $\mathbf{B}^{(n)}$.

2. **Itô–Lyons continuity and Stratonovich coincidence:** the unique rough differential equation solution $Y = \Phi(y_0, \mathbf{B}^{\mathrm{Strat}})$ of $dY_t = V(Y_t)\, d\mathbf{B}_t^{\mathrm{Strat}}$ ($Y_0 = y_0$) depends locally Lipschitz-continuously on $\mathbf{B}^{\mathrm{Strat}}$ in the $\alpha$-Hölder (and $p$-variation) rough-path metric and is almost surely indistinguishable from the classical Stratonovich SDE solution $dY_t = \sum_{j=1}^d V_j(Y_t) \circ dB_t^j$.

3. **Wong–Zakai theorem:** the ODE solutions $Y^{(n)}$ driven by dyadic piecewise-linear approximations $B^{(n)}$ converge uniformly on $[0, T]$ in probability (and a.s. along dyadic meshes) to the Stratonovich solution $Y$.

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Lévy area](../../../../Analysis/rough-paths-and-path-signatures/signature-of-a-path/levy-area.md)
- [Lyons's extension theorem: existence and uniqueness](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/exists-unique-extension.md)
- [Fisk–Stratonovich integral of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on


- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Lévy area](../../../../Analysis/rough-paths-and-path-signatures/signature-of-a-path/levy-area.md)
- [Lyons's extension theorem: existence and uniqueness](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/exists-unique-extension.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Fisk–Stratonovich integral of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)
- [Stratonovich chain rule for $C^3$ functions of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-chain-rule.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)
- [Multiplicativity criterion for a degree-two area lift](degree-two-area-lift-multiplicativity.md)
- [First-level additivity defect for rough integration of a one-form](rough-one-form-first-level-defect.md)

## Expansion

1. **Brownian lift and rough-path Kolmogorov continuity.** Apply the [degree-two area criterion](degree-two-area-lift-multiplicativity.md) by verifying the symmetric part and the area identity for the Brownian Stratonovich lift. Prove, for every $q\ge1$, bounds of order $|t-s|^q$ for both $\mathbb E\|B_t-B_s\|^{2q}$ and $\mathbb E\|\mathbb B^{\mathrm{Strat}}_{s,t}\|^q$. Use a rough-path Kolmogorov argument to obtain a $1/p$-Hölder rough-path modification for every $2<p<3$.
2. **Dyadic lift convergence.** Prove that the canonical degree-two lifts of the dyadic piecewise-linear interpolants converge almost surely to the Stratonovich lift in $\alpha$-Hölder rough-path distance for $1/3<\alpha<1/2$. This also gives geometricity in that topology and convergence in the corresponding $p$-variation distance for $p=1/\alpha$.
3. **Nonlinear Itô–Lyons solution map.** Use the [first-level additivity defect estimate](rough-one-form-first-level-defect.md) in the construction of rough integrals of one-forms. Establish the level-two defect bound and the passage from approximate to multiplicative increments. Prove existence and uniqueness for controlled rough differential equations with $C_b^3$ vector fields and the local Lipschitz estimates in the $\alpha$-Hölder and $p$-variation rough-path metrics.
4. **Stratonovich identification and Wong–Zakai.** Verify agreement with the classical ODE for piecewise-linear drivers and identify the continuous rough-path limit with the classical Stratonovich SDE solution up to indistinguishability. Deduce uniform convergence on $[0,T]$ of the dyadic ODE solutions almost surely and in probability.

## Sources

- P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Universitext, Springer (2020), [Springer](https://link.springer.com/book/10.1007/978-3-030-41556-3), Chapter 3 (Section 3.2), Chapter 8 (Theorem 8.5), and Chapter 9 (Theorem 9.1).
- P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge Studies in Advanced Mathematics 120, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511845079), Chapter 10 (Theorem 10.26) and Chapter 13 (Section 13.2).
- T. J. Lyons, *Differential equations driven by rough signals*, Rev. Mat. Iberoam. 14 (1998), 215–310, [DOI](https://doi.org/10.4171/RMI/240).
