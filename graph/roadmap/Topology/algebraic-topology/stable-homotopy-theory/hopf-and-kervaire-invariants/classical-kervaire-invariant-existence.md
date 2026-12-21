# Existence of framed manifolds of Kervaire invariant one in dimensions 2, 6, 14, 30, and 62

Closed stably framed smooth manifolds of Kervaire invariant one exist in dimensions $n = 2, 6, 14, 30$, and $62$ (corresponding to $j = 1, 2, 3, 4, 5$ in $n = 2^{j+1} - 2$). In dimensions $2, 6, 14$, they are represented under Pontryagin–Thom by the Hopf-map squares $\eta^2, \nu^2, \sigma^2$, while dimensions $30$ and $62$ are realized by $\theta_4 \in \pi_{30}^s$ and $\theta_5 \in \pi_{62}^s$.

For each $j \in \{1, 2, 3, 4, 5\}$, the class $h_j^2 \in \operatorname{Ext}_{\mathcal{A}_2}^{2, 2^{j+1}}(\mathbb{F}_2, \mathbb{F}_2)$ is a permanent cycle in the mod-$2$ Adams spectral sequence, detecting an element $\theta_j \in \pi_{2^{j+1}-2}^s$ with Kervaire invariant $\Phi(\theta_j) = 1$:

1. **$j = 1, 2, 3$ ($n = 2, 6, 14$):** because $h_1, h_2, h_3$ are permanent cycles detecting the division-algebra Hopf maps $\eta \in \pi_1^s$, $\nu \in \pi_3^s$, $\sigma \in \pi_7^s$, multiplicativity of the Adams spectral sequence ensures that $h_1^2, h_2^2, h_3^2$ are permanent cycles detecting $\theta_1 = \eta^2 \in \pi_2^s$, $\theta_2 = \nu^2 \in \pi_6^s$, and $\theta_3 = \sigma^2 \in \pi_{14}^s$ (geometrically realized by $S^1 \times S^1$, $S^3 \times S^3$, and $S^7 \times S^7$ framed by the Lie-group parallelizations of $S^1$ and $S^3$ and the octonionic parallelization of $S^7$).
2. **$j = 4$ ($n = 30$):** Mahowald and Tangora proved that all differentials $d_r(h_4^2)$ vanish in the mod-$2$ Adams spectral sequence, producing $\theta_4 \in \pi_{30}^s$ with $\Phi(\theta_4) = 1$.
3. **$j = 5$ ($n = 62$):** Barratt, Jones, and Mahowald constructed a permanent cycle $\theta_5 \in \pi_{62}^s$ detected by $h_5^2$ via Toda bracket relations, giving $\Phi(\theta_5) = 1$.

## Expansion

- Survival of the squares $h_j^2$ of the Hopf classes in the multiplicative Adams spectral sequence for $j=1,2,3$.
- The Mahowald–Tangora analysis of the possible differentials $d_r(h_4^2)$ into stem $29$ for $j=4$ in dimension $30$.
- The Barratt–Jones–Mahowald Toda-bracket construction of $\theta_5$ detected by $h_5^2$ for $j=5$ in dimension $62$.

## Depends on

- [Browder theorem on the Kervaire invariant](browder-kervaire-invariant-criterion.md)
- [Division-algebra Hopf maps in dimensions 1, 2, 4, and 8](division-algebra-hopf-maps.md)
- [Second stable homotopy group of spheres](../steenrod-algebra-and-adams-spectral-sequence/second-stable-stem-eta-squared.md)

## Proof depends on

- [Browder theorem on the Kervaire invariant](browder-kervaire-invariant-criterion.md)
- [Division-algebra Hopf maps in dimensions 1, 2, 4, and 8](division-algebra-hopf-maps.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Differential positions in nonnegative bidegrees](../../../../CategoryTheory/homological-algebra/spectral-sequences/differential-positions-in-nonnegative-bidegrees.md), for the possible target bidegree $(2+r,31+r)$ of $d_r(h_4^2)$ in stem $29$ for $r\ge 2$.

## Sources

- M. A. Kervaire and J. W. Milnor, [“Groups of homotopy spheres: I”](https://doi.org/10.2307/1970128), *Annals of Mathematics* **77** (1963), 504–537, Section 8.
- M. Mahowald and M. Tangora, [“Some differentials in the Adams spectral sequence”](https://doi.org/10.1016/0040-9383(67)90023-7), *Topology* **6** (1967), 349–369.
- M. G. Barratt, J. D. S. Jones, and M. E. Mahowald, [“Relations amongst Toda brackets and the Kervaire invariant in dimension 62”](https://doi.org/10.1112/jlms/s2-30.3.533), *Journal of the London Mathematical Society* **30** (1984), 533–550, Theorem A.
