# Divergence of the unweighted triangle sum on $T^2$ without Novikov completion

Dropping exactness and Novikov-ring convergence on the closed symplectic $2$-torus by setting $q = 1$ assigns unit weight to infinitely many unbounded-area holomorphic triangles between slopes $0$, $1$, and $\infty$, causing the unweighted $\mu^2$ structure-constant series to diverge.

Let $(T^2 = \mathbb R^2/\mathbb Z^2, \omega = dx \wedge dy)$ be the closed non-exact symplectic $2$-torus ($\int_{T^2} \omega = 1 \neq 0$) with the three linear Lagrangians $L_0 = \{y = 0\}$ (slope $0$), $L_1 = \{y = x + a_1\}$ (slope $1$), and $L_2 = \{x = a_2\}$ (slope $\infty$), where $c = a_1 + a_2 \in \mathbb R$.

1. **Divergence at $q = 1$:** By the universal-cover triangle classification, for every integer $k \in \mathbb Z$ with $k + c \neq 0$ there is a unique rigid orientation-preserving immersed holomorphic triangle $u_k$ with boundary on $(L_0, L_1, L_2)$, corners $(p_{01}, p_{12}, p_{02})$, positive sign $+1$, and symplectic area $\operatorname{Area}(u_k) = \frac{1}{2}(k + c)^2 \to +\infty$ as $|k| \to \infty$. Setting $q = 1$ (corresponding to $\tau \in \mathbb Z$, whereas $\operatorname{Im}\tau = 0$ more generally gives $|q| = 1$ on the unit circle; in either case dropping Novikov-ring completion) gives each triangle weight $1^{\operatorname{Area}(u_k)} = 1$, so the symmetric partial sums of non-constant triangles satisfy

$$
S_N = \sum_{\substack{|k| \le N \\ k + c \neq 0}} 1 = \begin{cases} 2N & \text{if } c \in \mathbb Z \text{ and } |c| \le N, \\ 2N + 1 & \text{otherwise}, \end{cases}
$$

which diverge to $+\infty$ as $N \to \infty$. Hence the unweighted triangle count cannot define $\mu^2(p_{12}, p_{01})$ over $\mathbb Z$ or $\mathbb C$.

2. **Necessity of Novikov completion or exactness:** Convergence of $\mu^2$ requires either weighting by the Novikov valuation ($\operatorname{val}(q^{\operatorname{Area}(u_k)}) = \frac{1}{2}(k + c)^2 \to +\infty$, or analytically $|q| < 1$) or restoring exactness by removing a puncture $p$ from the hexagonal complementary region of $T^2 \setminus (L_0 \cup L_1 \cup L_2)$ and choosing a primitive $\lambda$ ($\omega = d\lambda$ on $T^2 \setminus \{p\}$) together with balanced curve positions ($c \equiv \frac{1}{2} \pmod 1$, so the two complementary triangles have equal area and $\int_{L_i} \lambda = 0$ for all three curves), in which case Stokes' theorem bounds the area of every immersed polygon avoiding $p$ by the action difference of its corners and restricts the sum to finitely many triangles.

## Depends on

- [Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$](holomorphic-triangle-count-and-theta-structure-constants-on-two-torus.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Proof depends on

- [Holomorphic triangle count and theta-function structure constants on $(T^2, \omega)$](holomorphic-triangle-count-and-theta-structure-constants-on-two-torus.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §2.2 and §4, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, §1.2 (Remark 1.4 on exactness versus Novikov completion), [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
- K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, *Lagrangian Intersection Floer Theory: Anomaly and Obstruction*, AMS/IP Studies in Advanced Mathematics 46, 2009, §3.1, [doi:10.1090/amsip/046.1](https://doi.org/10.1090/amsip/046.1).
