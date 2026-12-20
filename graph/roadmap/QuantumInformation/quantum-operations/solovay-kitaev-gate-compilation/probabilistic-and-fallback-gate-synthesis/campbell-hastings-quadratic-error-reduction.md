# Campbell–Hastings quadratic error reduction by mixing unitaries

If a target unitary $U$ lies in the convex hull of exact unitaries $\{V_j\}$ each within operator-norm distance $\varepsilon$ of $U$ (up to global phase), then the corresponding mixed-unitary channel approximates $\mathcal{U}$ to diamond-norm error $O(\varepsilon^2)$, halving the asymptotic $T$-count of single-qubit synthesis.

Let $U \in \mathrm{U}(d)$ be a target unitary (in particular $d = 2$) and let $\{V_j\}_{j=1}^m \subset \mathrm{U}(d)$ be exact unitaries satisfying $\|V_j - U\|_\infty \le \varepsilon$ for every $j$ (after optimal global phase alignment) such that there exist probabilities $p_j \ge 0$ with $\sum_{j=1}^m p_j = 1$ and the first-order phase-aligned error cancels:

$$
\sum_{j=1}^{m} p_j\, V_j = (1 - \delta)\, U \qquad (0 \le \delta \le \varepsilon^2).
$$

Equivalently, writing $V_j = U e^{i H_j}$ with Hermitian $H_j$ obeying $\|H_j\|_\infty \le \theta$ and $\sum_{j=1}^m p_j H_j = 0$, the mixed-unitary channel $\mathcal{E}(\rho) = \sum_{j=1}^m p_j V_j \rho V_j^\dagger$ satisfies the **Campbell–Hastings mixing lemma**:

$$
\frac{1}{2}\left\| \mathcal{E} - \mathcal{U} \right\|_{\diamond} \le \theta^2 \qquad \bigl(\text{or } \tfrac{1}{2}\|\mathcal{E} - \mathcal{U}\|_{\diamond} \le \varepsilon^2 \text{ in Campbell's convex-hull bound}\bigr).
$$

For single-qubit $z$-rotations $R_z(\phi)$ synthesized over Clifford+$T$, mixing two deterministic approximations straddling $\phi$ with error $\approx \sqrt{\varepsilon}$ reduces the asymptotic $T$-count from $3\log_2(1/\varepsilon) + O(1)$ (Ross–Selinger) to $\frac{3}{2}\log_2(1/\varepsilon) + O(1)$ in diamond norm.

## Depends on

- [Mixed-unitary probabilistic single-qubit gate approximation](mixed-unitary-single-qubit-gate-approximation.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Proof depends on

- [Mixed-unitary probabilistic single-qubit gate approximation](mixed-unitary-single-qubit-gate-approximation.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Expansion

Break down into: (1) expansion $V_j \rho V_j^\dagger = U (\rho + i[H_j, \rho] + O(\|H_j\|^2)) U^\dagger$ showing linear cancellation when $\sum p_j H_j = 0$; (2) exact diamond-norm bound via Choi/Kraus representation of the difference channel $\mathcal{E} - \mathcal{U}$ (Campbell Lemma 1 / Hastings Lemma); (3) specialization to two $z$-rotations $R_z(\phi - \alpha)$ and $R_z(\phi + \beta)$ achieving $\varepsilon_\diamond = O(\alpha\beta)$.

## Sources

- E. Campbell, "Shorter gate sequences for quantum computing by mixing unitaries", *Physical Review A* **95** (2017), 042306, [doi:10.1103/PhysRevA.95.042306](https://doi.org/10.1103/PhysRevA.95.042306), Theorem 1 and Lemma 1.
- M. B. Hastings, "Turning gate synthesis errors into incoherent errors", *Quantum Information & Computation* **17** (2017), 488–494, [doi:10.26421/QIC17.5-6-5](https://doi.org/10.26421/QIC17.5-6-5), Lemma 1.
