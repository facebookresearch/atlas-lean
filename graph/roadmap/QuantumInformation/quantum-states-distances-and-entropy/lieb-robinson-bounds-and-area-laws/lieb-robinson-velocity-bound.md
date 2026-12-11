# Lieb–Robinson velocity bound for quantum spin systems

In a finite quantum lattice spin system with Nachtergaele–Sims norm $\|\Phi\|_\mu < \infty$ ($\mu > 0$), Heisenberg evolution obeys an effective light cone: for $A \in \mathcal{A}_x$ and $B \in \mathcal{A}_Y$ ($x \notin Y$), $\|[\tau_t(A), B]\| \le 2\|A\|\|B\|\,|Y|\,e^{-\mu(\operatorname{dist}(x, Y) - v_{\mathrm{LR}} |t|)}$ with $v_{\mathrm{LR}} = 2\|\Phi\|_\mu / \mu$.

Let $(\Lambda, \operatorname{dist})$ be a finite metric graph with local Hilbert-space dimension $d \ge 2$ and interaction $\Phi$ satisfying $\|\Phi\|_\mu < \infty$ for some $\mu > 0$, and define the *Lieb–Robinson velocity*

$$
v_{\mathrm{LR}} = \frac{2 \|\Phi\|_\mu}{\mu}.
$$

**(1) Single-site Lieb–Robinson bound.** (Lieb–Robinson 1972; Nachtergaele–Sims 2006, Theorem 1, equations (6)–(7)) For every site $x \in \Lambda$, subset $Y \subseteq \Lambda$ with $x \notin Y$, observables $A \in \mathcal{A}_x$ and $B \in \mathcal{A}_Y$, and time $t \in \mathbb{R}$,

$$
\bigl\|\bigl[\tau_t(A),\, B\bigr]\bigr\| \le 2\,\|A\|\,\|B\|\, |Y|\, e^{-\mu\bigl(\operatorname{dist}(x, Y) - v_{\mathrm{LR}} |t|\bigr)}.
$$

**(2) Extension to multi-site supports.** (Nachtergaele–Sims 2006, Section 2) For disjoint finite subsets $X, Y \subset \Lambda$ and observables $A \in \mathcal{A}_X$, $B \in \mathcal{A}_Y$, expanding $A$ in a local operator basis on $X$ and applying (1) to each site $x \in X$ yields

$$
\bigl\|\bigl[\tau_t(A),\, B\bigr]\bigr\| \le 2\, |Y|\, d^{2|X|}\, \|A\|\,\|B\|\, \sum_{x \in X} e^{-\mu\bigl(\operatorname{dist}(x, Y) - v_{\mathrm{LR}} |t|\bigr)}.
$$

 Thus commutators outside the space-time light cone $\operatorname{dist}(X, Y) > v_{\mathrm{LR}} |t|$ are exponentially suppressed uniformly in the system size $|\Lambda|$.

## Proof sketch

Define $C_B(x, t) = \sup_{A \in \mathcal{A}_x \setminus \{0\}} \frac{\|[\tau_t(A), B]\|}{\|A\|}$. Differentiating $f(t) = [\tau_t(A), B]$ and applying the Jacobi identity together with an auxiliary unitary conjugation that isolates terms $\Phi(Z)$ overlapping $x$ yields the integral inequality

$$
C_B(x, t) \le C_B(x, 0) + 2 \sum_{Z \ni x} \|\Phi(Z)\| \sum_{y \in Z} d^{2|Z|} \int_0^{|t|} C_B(y, s)\, ds
$$

with initial condition $C_B(x, 0) \le 2\|B\|\mathbf{1}_{x \in Y}$ (Nachtergaele–Sims 2006, Theorem 1). Iterating this Grönwall–Volterra inequality along chains $x = z_0, z_1, \dots, z_n \in Y$ and applying the triangle inequality $\operatorname{dist}(x, Y) \le \sum_{j=1}^n \operatorname{diam}(Z_j)$ produces the exponential series bound $2\|B\||Y| e^{-\mu \operatorname{dist}(x, Y)} \sum_{n=0}^\infty \frac{(2\|\Phi\|_\mu |t|)^n}{n!} = 2\|B\||Y| e^{-\mu(\operatorname{dist}(x, Y) - v_{\mathrm{LR}} |t|)}$.

## Depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](finite-range-quantum-lattice-spin-system.md)

## Proof depends on

- [Finite-range and exponentially decaying quantum lattice spin systems](finite-range-quantum-lattice-spin-system.md)

## Sources

- E. H. Lieb and D. W. Robinson, *The finite group velocity of quantum spin systems*, Commun. Math. Phys. 28 (1972), 251–257. <https://doi.org/10.1007/BF01645779>
- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Commun. Math. Phys. 265 (2006), 119–130, Theorem 1, equations (6)–(7). <https://doi.org/10.1007/s00220-006-1556-1>
- M. B. Hastings and T. Koma, *Spectral gap and exponential decay of correlations*, Commun. Math. Phys. 265 (2006), 781–804, Section 2. <https://doi.org/10.1007/s00220-006-0030-4>
