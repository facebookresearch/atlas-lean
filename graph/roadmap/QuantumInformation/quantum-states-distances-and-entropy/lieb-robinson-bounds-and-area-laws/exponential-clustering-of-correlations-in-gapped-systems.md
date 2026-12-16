# Exponential clustering of ground-state correlations in gapped spin systems

In a quantum lattice spin system with $\|\Phi\|_\mu < \infty$ and unique ground state $|\Omega\rangle$ of gap $\gamma > 0$, connected correlations between $A \in \mathcal{A}_x$ and $B \in \mathcal{A}_Y$ ($x \notin Y$) decay exponentially as $c(A, B)\,e^{-\mu' \operatorname{dist}(x, Y)}$ with $\mu' = \frac{\mu \gamma}{\gamma + 2 v_{\mathrm{LR}} \mu}$.

Let $(\Lambda, \operatorname{dist})$ be a finite metric graph with local Hilbert-space dimension $d \ge 2$ and interaction $\Phi$ satisfying $\|\Phi\|_\mu < \infty$ ($\mu > 0$, Lieb–Robinson velocity $v_{\mathrm{LR}} = 2\|\Phi\|_\mu / \mu$), and suppose $H_\Lambda = \sum_Z \Phi(Z)$ has a unique normalized ground state $|\Omega\rangle$ with energy $E_0 = 0$ (after shifting by $E_0 I$) separated from the rest of $\sigma(H_\Lambda)$ by a spectral gap $\gamma > 0$.

(Hastings–Koma 2006; Nachtergaele–Sims 2006, Theorem 2, equation (12)) For every site $x \in \Lambda$, subset $Y \subseteq \Lambda$ with $x \notin Y$, and observables $A \in \mathcal{A}_x$ and $B \in \mathcal{A}_Y$, define the inverse correlation length

$$
\mu' = \frac{\mu \gamma}{\gamma + 2 v_{\mathrm{LR}} \mu} \in (0, \mu).
$$

Then the connected two-point correlation function decays exponentially with distance $\operatorname{dist}(x, Y)$:

$$
\bigl|\langle \Omega | A B | \Omega \rangle - \langle \Omega | A | \Omega \rangle \langle \Omega | B | \Omega \rangle\bigr| \le c(A, B)\, e^{-\mu' \operatorname{dist}(x, Y)},
$$

where $c(A, B) = \|A\|\|B\|\left(1 + \frac{2 |Y|}{\pi} + \frac{1}{\sqrt{\pi \mu' \operatorname{dist}(x, Y)}}\right)$ (Nachtergaele–Sims 2006, Theorem 2, equations (11)–(12)). (For multi-site $A \in \mathcal{A}_X$, the Hastings–Koma theorem gives the analogous exponential decay in $\operatorname{dist}(X, Y)$ with prefactor scaling with $|X|, |Y|$.)

## Proof sketch

Without loss of generality replace $A$ by $A - \langle \Omega | A | \Omega \rangle I$ so $\langle \Omega | A | \Omega \rangle = 0$. Using the spectral gap $\gamma > 0$ and the Gaussian filter $\frac{1}{2\pi i} \int_{-\infty}^\infty \frac{e^{-\alpha t^2}}{t + i 0^+} \langle \Omega | [\tau_t(A), B] | \Omega \rangle\, dt$ (with $\alpha > 0$ chosen optimally), the negative-frequency part of $\langle \Omega | A e^{-it H_\Lambda} B | \Omega \rangle$ is suppressed by $e^{-\gamma^2 / (4\alpha)}$ because $H_\Lambda \ge \gamma$ on $|\Omega\rangle^\perp$. Splitting the time integral at some $|t| = T$, the short-time part $|t| \le T$ is bounded by the Lieb–Robinson commutator bound $O(|Y| e^{-\mu(\operatorname{dist}(x, Y) - v_{\mathrm{LR}} T)})$ while the tail $|t| > T$ is bounded by the Gaussian tail $e^{-\alpha T^2}$. Choosing $T$ proportional to $\operatorname{dist}(x, Y)$ and $\alpha$ proportional to $1/\operatorname{dist}(x, Y)$, with constants chosen so that the Lieb–Robinson, Gaussian-tail and filter exponents balance, yields exponential decay in $\operatorname{dist}(x, Y)$.

## Depends on

- [Lieb–Robinson velocity bound for quantum spin systems](lieb-robinson-velocity-bound.md)
- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

- [Lieb–Robinson velocity bound for quantum spin systems](lieb-robinson-velocity-bound.md)

## Sources

- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Commun. Math. Phys. 265 (2006), 119–130, Theorem 2, equations (11)–(12). <https://doi.org/10.1007/s00220-006-1556-1>
- M. B. Hastings and T. Koma, *Spectral gap and exponential decay of correlations*, Commun. Math. Phys. 265 (2006), 781–804, Theorem 1. <https://doi.org/10.1007/s00220-006-0030-4>
