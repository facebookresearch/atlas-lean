# Lekili–Polishchuk wrapped HMS for punctured surfaces and nodal stacky curves

For a $d$-punctured torus $T_d$, the compact and wrapped Fukaya categories are mirror over $\mathbb Z$ to $\operatorname{Perf}(C_d)$ and $D^b \operatorname{Coh}(C_d)$ of the Néron $d$-gon nodal curve, and more generally partially wrapped Fukaya categories of punctured genus-$g$ surfaces match derived categories of Auslander orders over nodal stacky curves.

1. **Arithmetic mirror symmetry for the $d$-punctured torus (Lekili–Polishchuk 2017):** Let $T_d$ ($d \ge 1$) be the $d$-punctured $2$-torus viewed as a Liouville domain, and let $C_d$ be the standard Néron $d$-gon projective nodal curve over $\mathbb Z$ (for $d = 1$, the nodal projective cubic $\{y^2 z + xyz = x^3\} \subset \mathbb P^2_{\mathbb Z}$; for $d \ge 2$, a cycle of $d$ projective lines meeting transversely at $d$ nodes). Then there are triangulated equivalences defined over $\mathbb Z$:

$$
D^\pi \mathcal F(T_d) \xrightarrow{\;\sim\;} \operatorname{Perf}(C_d), \qquad D^\pi \mathcal W(T_d) \xrightarrow{\;\sim\;} D^b \operatorname{Coh}(C_d),
$$

intertwining the full inclusion $\mathcal F(T_d) \hookrightarrow \mathcal W(T_d)$ with $\operatorname{Perf}(C_d) \hookrightarrow D^b \operatorname{Coh}(C_d)$.

2. **Partially wrapped surfaces and Auslander orders (Lekili–Polishchuk 2018, Theorem A):** Over a field $\mathbb K$, let $\mathbf C$ be a balloon chain $C(r_0, \dots, r_n; k_1, \dots, k_{n-1})$ ($r_0, r_n \ge 0$, $r_i \ge 1$ for $1 \le i \le n - 1$) or a balloon ring $R(r_1, \dots, r_n; k_1, \dots, k_n)$ ($r_i \ge 1$) of weighted projective lines glued along stacky nodes $\{xy = 0\} / \mu_{r_i}$ with non-balanced action $\zeta \cdot (x, y) = (\zeta^{k_i} x, \zeta y)$ ($k_i \in (\mathbb Z/r_i\mathbb Z)^*$), and let $\mathcal A_{\mathbf C}$ be its Auslander order. Setting $p_i = \gcd(k_i + 1, r_i)$ and $d_i = r_i / p_i$, there are derived equivalences (for gradings determined by the $k_i$):

$$
D^b(\mathcal A_C\text{-}\operatorname{mod}) \simeq \mathcal W\bigl(g;\, r_0, (2d_1)^{p_1}, \dots, (2d_{n-1})^{p_{n-1}}, r_n\bigr), \qquad g = \tfrac{1}{2}\sum_{i=1}^{n-1}(r_i - p_i),
$$

for balloon chains, and

$$
D^b(\mathcal A_R\text{-}\operatorname{mod}) \simeq \mathcal W\bigl(g;\, (2d_1)^{p_1}, \dots, (2d_n)^{p_n}\bigr), \qquad g = 1 + \tfrac{1}{2}\sum_{i=1}^{n}(r_i - p_i),
$$

for balloon rings, realizing arbitrary genus $g \ge 0$ via non-balanced stacky nodes (while balanced nodes $k_i \equiv -1 \pmod{r_i}$ give $g = 0$ for chains and $g = 1$ for rings), and stop-removal localization recovers $D^b \operatorname{Coh}(\mathbf C)$.

## Depends on

- [Wrapped Fukaya categories of punctured surfaces via gentle algebras](wrapped-fukaya-category-of-punctured-surfaces-via-gentle-algebras.md)
- [Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness](punctured-torus-four-gon-and-mu3-non-formality-witness.md)

## Proof depends on

- [Wrapped Fukaya categories of punctured surfaces via gentle algebras](wrapped-fukaya-category-of-punctured-surfaces-via-gentle-algebras.md)
- [Punctured-torus holomorphic $4$-gon and $\mu^3$ non-formality witness](punctured-torus-four-gon-and-mu3-non-formality-witness.md)

## Expansion

An expansion of the Lekili–Polishchuk mirror theorems breaks into:

- **Generating collections of curves and arcs on $T_d$:** identifying the $d$-gon of compact/non-compact generators of $\mathcal F(T_d)$ and $\mathcal W(T_d)$ and computing their endomorphism $A_\infty$-algebras over $\mathbb Z$ via gentle-algebra/Massey calculations;
- **Auslander orders on nodal stacky curves (Burban–Drozd / Lekili–Polishchuk §1):** constructing the finite-global-dimension noncommutative order $\mathcal A = \operatorname{End}(\mathcal G)$ from a tilting generator on a chain or ring of weighted projective balloons;
- **Strip-gluing matching of quiver presentations (Lekili–Polishchuk §2–3):** assembling arbitrary genus-$g$ surfaces from annuli and strips encoded by permutations $\sigma_i$, computing their HKK gentle quiver algebra, and verifying exact isomorphism with the Auslander order and its stop-removal localization.

## Sources

- Y. Lekili and A. Polishchuk, *Arithmetic mirror symmetry for genus $1$ curves with $n$ marked points*, Selecta Math. (N.S.) 23 (2017), 1851–1907, Theorem A, [doi:10.1007/s00029-016-0286-2](https://doi.org/10.1007/s00029-016-0286-2).
- Y. Lekili and A. Polishchuk, *Auslander orders over nodal stacky curves and partially wrapped Fukaya categories*, J. Topol. 11 (2018), 615–644, Theorems A and B, [doi:10.1112/topo.12064](https://doi.org/10.1112/topo.12064).
