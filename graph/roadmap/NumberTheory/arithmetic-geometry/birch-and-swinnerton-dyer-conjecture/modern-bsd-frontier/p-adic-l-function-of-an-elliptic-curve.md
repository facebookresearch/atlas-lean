# p-adic L-function of a modular elliptic curve

For a modular elliptic curve $E/\mathbb{Q}$ and a prime $p$ of good ordinary or multiplicative reduction with unit Hecke root $\alpha \in \mathbb{Z}_p^\times$, interpolation of the algebraic central values $L(E,\bar\chi,1)/\Omega_E^+$ determines the bounded even measure. The Mazur–Swinnerton-Dyer function $L_p(E,\alpha,s)$ on $\mathbb Z_p$ is one Mellin branch of that measure, not the full interpolation datum.

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$, and let $p$ be a prime at which $E$ has either good ordinary reduction ($p \nmid N$ and $p \nmid a_p(E)$) or multiplicative reduction ($p \parallel N$). Let $\alpha \in \mathbb{Z}_p^\times$ be the unique $p$-adic unit root of $X^2 - a_p(E) X + p$ in the good ordinary case, or $\alpha = a_p(E) \in \{1, -1\}$ in the multiplicative case (where $\alpha = +1$ for split multiplicative reduction and $\alpha = -1$ for nonsplit multiplicative reduction).

Let $\Omega_E^+ = \int_{E(\mathbb{R})^0} |\omega_E|$ denote the fundamental real period of $E$ on the identity component of $E(\mathbb{R})$. The **Mazur–Swinnerton-Dyer $p$-adic $L$-function** $L_p(E, \alpha, s)$ is the $p$-adic analytic function on $\mathbb{Z}_p$ defined as the $p$-adic Mellin transform

$$
L_p(E, \alpha, s) = \int_{\mathbb{Z}_p^\times} \langle x \rangle^{s - 1} \, d\mu_{E, \alpha}(x)
$$

of the modular-symbol measure $\mu_{E, \alpha}$ on $\mathbb{Z}_p^\times$ (where $\langle x \rangle$ is the projection to $1 + p\mathbb{Z}_p$, or $1 + 4\mathbb{Z}_2$ for $p = 2$). Writing $L_p(E, \alpha, \chi, 1)$ for the integral $\int_{\mathbb{Z}_p^\times} \chi(x)\, d\mu_{E, \alpha}(x)$ at each finite-order Dirichlet character $\chi$ of $p$-power conductor $p^m$ with $\chi(-1) = 1$, the even measure $\mu_{E, \alpha}$ (on $\mathbb{Z}_p^\times / \{\pm 1\}$) is uniquely determined by the interpolation formula

$$
L_p(E, \alpha, \chi, 1) = \frac{1}{\alpha^m} \cdot \frac{p^m}{\tau(\bar{\chi})} \cdot e_p(\alpha, \chi) \cdot \frac{L(E, \bar{\chi}, 1)}{\Omega_E^+},
$$

where $\tau(\bar{\chi})$ is the Gauss sum, $e_p(\alpha, \chi) = 1$ for $m \ge 1$, and for the trivial character $\chi = \mathbf{1}$ ($m = 0$) the Euler-like factor is

$$
e_p(\alpha, \mathbf{1}) = \begin{cases} (1 - \alpha^{-1})^2 & \text{if } p \nmid N \text{ (good ordinary)}, \\ 1 - \alpha^{-1} & \text{if } p \parallel N \text{ (multiplicative)}. \end{cases}
$$

## Expansion

Decompose the construction following Mazur–Swinnerton-Dyer (1974, §9) and Mazur–Tate–Teitelbaum (1986, Chapter I, §§13–14):

- Manin's modular symbols $[a/m]_E^+ \in \mathbb{Q}$ attached to the newform $f_E$ of weight $2$ and level $N$ and the Birch–Manin rationality/integrality theorem;
- construction of the bounded $\alpha$-stabilized distribution $\mu_{E, \alpha}$ on $\mathbb{Z}_p^\times$ from the $U_p$-stabilized modular symbols;
- verification of the $p$-adic Mellin transform and the interpolation formula at all even Dirichlet characters of $p$-power conductor.

## Depends on

- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), identifying $E$ with a weight-$2$ newform $f_E$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the central values $L(E, \bar{\chi}, 1)$
- [Néron differential and real period of an elliptic curve over Q](../invariants-and-conjecture/neron-differential-and-real-period.md), for the fundamental real period $\Omega_E^+$

## Proof depends on

- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), providing the newform $f_E$
- [Modular parametrization of an elliptic curve over $\mathbb{Q}$](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/modular-parametrization-of-an-elliptic-curve.md), providing the modular parametrization $X_0(N) \to E$ and period map

## Sources

- Barry Mazur and H. P. F. Swinnerton-Dyer, [*Arithmetic of Weil curves*](https://doi.org/10.1007/BF01389997), Invent. Math. 25 (1974), 1–61, §9, pp. 42–48.
- Barry Mazur, John Tate, and Jeremy Teitelbaum, [*On $p$-adic analogues of the conjectures of Birch and Swinnerton-Dyer*](https://doi.org/10.1007/BF01388731), Invent. Math. 84 (1986), 1–48, Chapter I, §§13–14, pp. 24–28.
