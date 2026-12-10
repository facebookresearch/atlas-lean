# RTT relation and commuting quantum transfer matrices

Local Lax operators obeying the Faddeev–Reshetikhin–Takhtajan RTT relation multiply into a monodromy matrix whose trace yields a one-parameter commuting family of transfer matrices $[t(u), t(v)] = 0$.

Let $V_0 \cong \mathbb{C}^d$ be an auxiliary space and $\mathcal{H} = \bigotimes_{n=1}^L \mathcal{H}_n$ be the Hilbert space of a finite quantum lattice chain of length $L \ge 1$. Suppose $R(u) \in \operatorname{End}(V_0 \otimes V_0)$ is a solution of the quantum Yang–Baxter equation, and for each site $n = 1, \dots, L$, $L_n(u) \in \operatorname{End}(V_0 \otimes \mathcal{H}_n)$ is a local quantum Lax operator satisfying the **local RTT relation** on $V_0 \otimes V_0' \otimes \mathcal{H}_n$:

$$
R_{12}(u - v)\, (L_n(u) \otimes I_{V_0'})\, (I_{V_0} \otimes L_n(v)) = (I_{V_0} \otimes L_n(v))\, (L_n(u) \otimes I_{V_0'})\, R_{12}(u - v).
$$

Define the **monodromy matrix** $T(u) \in \operatorname{End}(V_0 \otimes \mathcal{H})$ as the ordered product over the auxiliary space $V_0$ (with site operators acting on distinct tensor factors $\mathcal{H}_n$), and the **transfer matrix** $t(u) \in \operatorname{End}(\mathcal{H})$ as its partial trace over $V_0$:

$$
T(u) = L_L(u) L_{L-1}(u) \cdots L_1(u), \qquad t(u) = \operatorname{tr}_{V_0} T(u).
$$

**Theorem (Faddeev–Sklyanin–Takhtajan 1979; Baxter).**

1. **Global RTT (coproduct) relation:** Because operators on distinct sites $\mathcal{H}_n$ commute, the monodromy matrix $T(u)$ satisfies the same intertwining relation on $V_0 \otimes V_0' \otimes \mathcal{H}$:

$$
R_{12}(u - v)\, T_1(u)\, T_2(v) = T_2(v)\, T_1(u)\, R_{12}(u - v).
$$

2. **Commuting transfer matrices:** For every pair $u, v \in \mathbb{C}$ such that $R(u - v)$ is invertible, conjugating by $R_{12}(u - v)^{-1}$ and taking the partial trace $\operatorname{tr}_{V_0 \otimes V_0'}$ yields

$$
[t(u),\, t(v)] = 0.
$$

Expanding $\log t(u)$ around the regularity point $u_0 = \frac{i}{2}$ where the XXX Lax operator $L_n(u) = (u - \frac{i}{2})I + i P_{0n}$ evaluates to $L_n(i/2) = i P_{0n}$ (proportional to the permutation operator on $\mathbb{C}^2 \otimes \mathbb{C}^2$) generates mutually commuting local conserved quantum charges on the finite chain, with the first logarithmic derivative $t'(i/2) t(i/2)^{-1} = -i \sum_{n=1}^L P_{n, n+1}$ recovering the nearest-neighbor spin-$1/2$ Heisenberg XXX Hamiltonian up to an affine rescaling.

## Depends on

- [Quantum Yang–Baxter equation](quantum-yang-baxter-equation.md)

## Proof depends on

- [Quantum Yang–Baxter equation](quantum-yang-baxter-equation.md)

## Sources

- L. A. Takhtadzhan and L. D. Faddeev, "The quantum method of the inverse problem and the Heisenberg XYZ model", *Russian Mathematical Surveys* 34 (1979), 11–68. https://doi.org/10.1070/RM1979v034n05ABEH003909, §2, Theorem 1 (global RTT relation and commutativity of transfer matrices).
- R. J. Baxter, *Exactly Solved Models in Statistical Mechanics*, Academic Press, 1982 (ISBN 978-0-12-083180-7; Dover reprint 2007, ISBN 978-0-486-46271-4), Chapter 9, §9.6 (commuting transfer matrices from the Yang–Baxter equation).
- V. E. Korepin, N. M. Bogoliubov and A. G. Izergin, *Quantum Inverse Scattering Method and Correlation Functions*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 1993. https://doi.org/10.1017/CBO9780511628832, Chapter VI, §1–§2 (monodromy matrix, RTT algebra, and local Hamiltonians).
