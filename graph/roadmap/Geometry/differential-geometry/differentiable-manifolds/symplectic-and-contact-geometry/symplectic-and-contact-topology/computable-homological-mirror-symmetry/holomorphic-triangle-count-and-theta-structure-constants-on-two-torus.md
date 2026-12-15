# Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$

On the area-$1$ symplectic $2$-torus with three linear Lagrangians of slopes $0$, $1$, and $\infty$, lifting to $\mathbb R^2$ produces one immersed holomorphic right triangle of area $(k+c)^2/2$ for every $k \in \mathbb Z$, yielding the Polishchuk–Zaslow Jacobi theta structure constant $\sum_{k \in \mathbb Z} q^{(k+c)^2/2}$.

Let $(T^2 = \mathbb R^2/\mathbb Z^2, \omega = dx \wedge dy)$ be the symplectic $2$-torus of unit area ($A = 1$) with standard complex structure $J_0(\partial_x) = \partial_y$ and Novikov / Kähler parameter $q = e^{2\pi i \tau}$ ($\operatorname{Im}\tau > 0$, so $|q| < 1$; for zero $B$-field and $A = 1$, $\tau = i$ and $q = e^{-2\pi}$). Consider the three linear Lagrangian branes (with trivial local systems and standard gradings in $[0, 1/2]$):

$$
L_0 = \{y = 0\}, \qquad L_1 = \{y = x + a_1\}, \qquad L_2 = \{x = a_2\} \pmod{\mathbb Z^2},
$$

of slopes $0$, $1$, and $\infty$, respectively, and set $c = a_1 + a_2 \in \mathbb R$.

1. **Unique pairwise intersections:** Assume $c = a_1 + a_2 \notin \mathbb Z$ so that $L_0 \cap L_1 \cap L_2 = \emptyset$ (for $c \in \mathbb Z$, the three lines share a triple intersection requiring a small Hamiltonian perturbation to separate the $k = -c$ constant triangle). Since $\det\binom{1\;1}{0\;1} = \det\binom{1\;0}{1\;1} = \det\binom{1\;0}{0\;1} = 1$, each pair meets transversely in a unique point of Maslov degree $0$: $p_{01} = (-a_1, 0) \in L_0 \cap L_1$, $p_{12} = (a_2, c) \in L_1 \cap L_2$, and $p_{02} = (a_2, 0) \in L_0 \cap L_2$.

2. **Exact immersed triangle classification and areas:** Under the Polishchuk–Zaslow / Auroux boundary convention for $\mu^2 : CF^0(L_1, L_2) \otimes CF^0(L_0, L_1) \to CF^0(L_0, L_2)$—where strip boundary conditions put $L_i$ on $t = 1$ and $L_j$ on $t = 0$ for $CF^*(L_i, L_j)$, so the boundary arcs $(L_0, L_1, L_2)$ appear in clockwise cyclic order from the output $p_{02}$ (equivalently, $(L_0, L_2, L_1)$ counterclockwise, corresponding under Seidel's opposite boundary convention to $(L_2, L_1, L_0)$)—lifting an immersed holomorphic triangle $u : (D^2, \zeta_0, \zeta_1, \zeta_2) \to T^2$ to the universal cover $\mathbb R^2$ with vertex $p_{01}$ fixed at $A = (-a_1, 0)$ fixes the lifts $\widetilde L_0 = \{y = 0\}$ and $\widetilde L_1 = \{y = x + a_1\}$, while the third edge lies on $\widetilde L_2^{(k)} = \{x = a_2 + k\}$ for a unique integer $k \in \mathbb Z$. The resulting Euclidean right triangle has vertices $A = (-a_1, 0)$, $C_k = (a_2 + k, 0)$, and $B_k = (a_2 + k, k + c)$, with strictly positive oriented determinant $\det(C_k - A, B_k - A) = (k + c)^2 > 0$ for every $k \in \mathbb Z$ (both $k + c > 0$ and $k + c < 0$). By the Riemann mapping theorem, each $k \in \mathbb Z$ yields a unique rigid orientation-preserving immersed holomorphic triangle $u_k$ of exact symplectic area

$$
\operatorname{Area}(u_k) = \frac{1}{2}(k + c)^2.
$$

3. **Theta-function structure constants and $\mathcal O(1)$ multiplication:** Summing $q^{\operatorname{Area}(u_k)}$ over all $k \in \mathbb Z$ gives the exact $A_\infty$ composition $\mu^2 : CF^0(L_1, L_2) \otimes CF^0(L_0, L_1) \to CF^0(L_0, L_2)$:

$$
\mu^2(p_{12}, p_{01}) = \left(\sum_{k \in \mathbb Z} q^{(k + c)^2 / 2}\right) p_{02} = \theta[c, 0](\tau, 0)\, p_{02} = e^{\pi i \tau c^2}\,\theta(\tau, c\tau)\, p_{02},
$$

matching evaluation of the global theta section $\theta(\tau, z) \in H^0(E_\tau, \mathcal O(1))$ at the mirror skyscraper point $x_0 = c\tau \in E_\tau$ up to the canonical trivialization factor $e^{\pi i \tau c^2}$ (adding flat holonomy $e^{2\pi i \beta}$ along $L_2$ inserts $e^{2\pi i (k+c)\beta}$, yielding $\theta[c, \beta](\tau, 0) = e^{\pi i \tau c^2 + 2\pi i c\beta}\,\theta(\tau, c\tau + \beta)$). Applying the identical universal-cover triangle count to slopes $(0, 1, 2)$ representing $(\mathcal O, \mathcal O(1), \mathcal O(2))$ yields areas $n^2$ and $(n + \frac{1}{2})^2$ at the two intersections $e_1 = (0, 0), e_2 = (\frac{1}{2}, 0) \in L_0 \cap L_2$, reproducing the Jacobi addition identity for multiplication of sections $H^0(\mathcal O(1)) \otimes H^0(\mathcal O(1)) \to H^0(\mathcal O(2))$:

$$
\theta(\tau, z)^2 = \theta[0, 0](2\tau, 0)\,\theta[0, 0](2\tau, 2z) + \theta\bigl[\tfrac{1}{2}, 0\bigr](2\tau, 0)\,\theta\bigl[\tfrac{1}{2}, 0\bigr](2\tau, 2z).
$$

## Depends on

- [Linear Lagrangian branes on the symplectic $2$-torus](linear-lagrangian-branes-on-the-symplectic-two-torus.md)
- [The theta function with characteristic](../../../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [The Riemann form](../../../complex-geometry/riemann-forms-of-complex-tori/riemann-form.md)

## Proof depends on

- [Linear Lagrangian branes on the symplectic $2$-torus](linear-lagrangian-branes-on-the-symplectic-two-torus.md)
- [The theta function with characteristic](../../../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [The Riemann form](../../../complex-geometry/riemann-forms-of-complex-tori/riemann-form.md)

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §4 and §5.2 (Triangle counts and theta-function composition), [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, §2.1–2.2, [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
