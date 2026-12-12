# Magnitude-approximation reduction for general single-qubit gate synthesis

Approximating an arbitrary single-qubit unitary $U \in \mathrm{SU}(2)$ over a finite universal gate set reduces to a single magnitude-approximation problem (requiring only one non-trivial diagonal entry bound instead of three Euler angles), cutting deterministic sequence length by a factor of $7/9$ and further reducing probabilistic $T$-count.

Let $\mathcal{G}$ be a finite universal single-qubit gate set (such as Clifford+$T$ or $V$-basis) whose exact circuits form a dense subgroup of $\mathrm{PU}(2)$, and let $U \in \mathrm{SU}(2)$ be an arbitrary target single-qubit unitary (not necessarily a $z$-rotation).

Standard Euler-angle synthesis decomposes $U = R_z(\phi_1) R_x(\phi_2) R_z(\phi_3)$ and approximates each of the three rotations independently to error $\varepsilon/3$, incurring $3 \times$ the cost of a single $z$-rotation ($\approx 9 \log_2(1/\varepsilon)$ $T$-gates over Clifford+$T$).

By reducing general unitary approximation to the **magnitude approximation problem**—finding an exact circuit $V \in \langle \mathcal{G} \rangle$ whose top-left entry magnitude $|V_{00}|$ approximates $|U_{00}|$ to precision $O(\varepsilon)$ (specifically solving a norm equation in the associated cyclotomic/quaternion ring with only one real magnitude constraint instead of full phase matching) and absorbing the remaining two phases into two $z$-rotations—Kliuchnikov–Lauter–Minko–Paetznick–Petit prove:

1. **Deterministic $7/9$ reduction:** Any general single-qubit unitary $U \in \mathrm{SU}(2)$ can be deterministically approximated to error $\varepsilon$ in operator norm with sequence length at most $7/9$ of three-Euler-angle synthesis (specifically $\approx 7 \log_2(1/\varepsilon) + O(1)$ $T$-gates for Clifford+$T$ instead of $9 \log_2(1/\varepsilon)$).
2. **Probabilistic mixing:** Combining magnitude approximation with mixed-unitary / convex-hull protocols further halves the asymptotic $T$-count in diamond norm for general single-qubit unitaries (reaching $\approx \frac{7}{2}\log_2(1/\varepsilon)$ or $\approx \frac{3}{2}\log_2(1/\varepsilon)$ with fallback/catalytic extensions depending on the gate set).

## Depends on

- [Campbell–Hastings quadratic error reduction by mixing unitaries](campbell-hastings-quadratic-error-reduction.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Proof depends on

- [Campbell–Hastings quadratic error reduction by mixing unitaries](campbell-hastings-quadratic-error-reduction.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Expansion

Break down into: (1) parameterization of $\mathrm{SU}(2)$ as $R_z(\alpha) V R_z(\beta)$ where only $|V_{00}| = |U_{00}|$ must be matched; (2) reduction of magnitude approximation $|V_{00}| \in [c - \varepsilon, c + \varepsilon]$ to a two-dimensional lattice / Diophantine norm equation over $\mathbb{Z}[\sqrt{2}]$ of volume scaling as $\varepsilon^{-1}$ rather than $\varepsilon^{-3}$; (3) composition with two $z$-rotation syntheses and probabilistic mixing over the convex hull.

## Sources

- V. Kliuchnikov, K. Lauter, R. Minko, A. Paetznick, and C. Petit, "Shorter quantum circuits via single-qubit gate approximation", *Quantum* **7** (2023), 1208, [doi:10.22331/q-2023-12-18-1208](https://doi.org/10.22331/q-2023-12-18-1208) (arXiv:2203.10064v2, Sections 2–4).
