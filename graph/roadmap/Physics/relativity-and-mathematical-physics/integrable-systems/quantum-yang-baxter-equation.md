# Quantum Yang–Baxter equation

The quantum Yang–Baxter equation $R_{12}(u-v)R_{13}(u)R_{23}(v) = R_{23}(v)R_{13}(u)R_{12}(u-v)$ expresses factorized two-body scattering consistency and underlies solvable quantum spin chains, vertex models, and quantum groups.

Let $V$ be a finite-dimensional complex vector space ($\dim V = d \ge 2$) and let $R(u) \in \operatorname{End}(V \otimes V)$ be a family of linear operators depending rationally, trigonometrically, or elliptically on a complex spectral parameter $u \in \mathbb{C}$. On the triple tensor product $V_1 \otimes V_2 \otimes V_3$ ($V_j = V$), define $R_{12}(u) = R(u) \otimes I_V$, $R_{23}(u) = I_V \otimes R(u)$, and $R_{13}(u) = P_{23} R_{12}(u) P_{23}$, where $P(x \otimes y) = y \otimes x$ is the permutation operator on $V \otimes V$.

The operator family $R(u)$ satisfies the **quantum Yang–Baxter equation (QYBE)** with difference spectral parameter if for all $u, v \in \mathbb{C}$ (outside poles),

$$
R_{12}(u - v)\, R_{13}(u)\, R_{23}(v) = R_{23}(v)\, R_{13}(u)\, R_{12}(u - v) \qquad \text{in } \operatorname{End}(V \otimes V \otimes V).
$$

Equivalently, setting $\check{R}(u) = P R(u)$, the braided form reads

$$
\check{R}_{12}(u - v)\, \check{R}_{23}(u)\, \check{R}_{12}(v) = \check{R}_{23}(v)\, \check{R}_{12}(u)\, \check{R}_{23}(u - v).
$$

**Canonical rational solution (Yang's XXX $R$-matrix):** For any dimension $d \ge 2$ and coupling parameter $\eta \in \mathbb{C}$, the linear rational operator

$$
R(u) = u\, I_{V \otimes V} + i\eta\, P
$$

solves the quantum Yang–Baxter equation identically for all $u, v \in \mathbb{C}$ (verified directly from $P_{12} P_{13} = P_{23} P_{12} = P_{13} P_{23}$ and $P^2 = I$), is invertible whenever $u \ne \pm i\eta$, and reduces in the semiclassical expansion $R(u) = u(I + \hbar r(u) + O(\hbar^2))$ (with $\eta = -i\hbar$) to the rational classical $r$-matrix $r(u) = P / u$.

## Depends on

- [Classical r-matrix and Sklyanin Poisson brackets](classical-r-matrix-and-sklyanin-poisson-bracket.md)

## Proof depends on

None.

## Sources

- C. N. Yang, "Some exact results for the many-body problem in one dimension with repulsive delta-function interaction", *Physical Review Letters* 19 (1967), 1312–1315. https://doi.org/10.1103/PhysRevLett.19.1312, eq. (8) (Yang's consistency relation for factorized two-body scattering).
- R. J. Baxter, *Exactly Solved Models in Statistical Mechanics*, Academic Press, 1982 (ISBN 978-0-12-083180-7; Dover reprint 2007, ISBN 978-0-486-46271-4), Chapter 9, §9.6 (star–triangle and Yang–Baxter relation for vertex models).
- V. E. Korepin, N. M. Bogoliubov and A. G. Izergin, *Quantum Inverse Scattering Method and Correlation Functions*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 1993. https://doi.org/10.1017/CBO9780511628832, Chapter VI, §1 (quantum Yang–Baxter equation and rational XXX $R$-matrix).
