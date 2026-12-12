# Finite-range and exponentially decaying quantum lattice spin systems

A finite quantum lattice spin system assigns $\mathbb{C}^d$ to each site of a metric graph $(\Lambda, \operatorname{dist})$ with local interaction $\Phi(Z) \in \mathcal{A}_Z$ and Heisenberg evolution $\tau_t(A) = e^{itH_\Lambda}Ae^{-itH_\Lambda}$; locality is measured by $\|\Phi\|_\mu = \sup_x \sum_{Z \ni x} |Z| d^{2|Z|} \|\Phi(Z)\| e^{\mu\operatorname{diam}(Z)}$.

Let $(\Lambda, \operatorname{dist})$ be a finite metric space (typically a finite subset of a $D$-dimensional lattice $\mathbb{Z}^D$ with graph distance), and associate to each site $x \in \Lambda$ a local Hilbert space $\mathcal{H}_x = \mathbb{C}^d$ ($d \ge 2$). For any subset $X \subseteq \Lambda$, let $\mathcal{A}_X = \mathcal{L}(\bigotimes_{x \in X} \mathcal{H}_x) \otimes I_{\Lambda \setminus X}$ be the algebra of observables supported on $X$.

**(1) Local interaction and Heisenberg dynamics.** (Nachtergaele–Sims 2006, Section 2) A *quantum spin interaction* assigns a Hermitian operator $\Phi(Z) = \Phi(Z)^\dagger \in \mathcal{A}_Z$ to each nonempty subset $Z \subseteq \Lambda$, defining the total Hamiltonian $H_\Lambda = \sum_{Z \subseteq \Lambda} \Phi(Z)$ and the one-parameter automorphism group of *Heisenberg time evolution*

$$
\tau_t(A) = e^{i t H_\Lambda}\, A\, e^{-i t H_\Lambda}, \qquad t \in \mathbb{R},\; A \in \mathcal{A}_\Lambda.
$$

An interaction has *finite range $R \ge 0$* if $\Phi(Z) = 0$ whenever $\operatorname{diam}(Z) = \max_{x, y \in Z} \operatorname{dist}(x, y) > R$.

**(2) Exponentially decaying interaction norm.** (Nachtergaele–Sims 2006, equation (1)) For a decay parameter $\mu > 0$, the *Nachtergaele–Sims $\mu$-norm* of $\Phi$ is

$$
\|\Phi\|_\mu = \sup_{x \in \Lambda} \sum_{Z \subseteq \Lambda : x \in Z} |Z|\, d^{2|Z|}\, \|\Phi(Z)\|\, e^{\mu \operatorname{diam}(Z)} < \infty
$$

(every finite-range, bounded-degree interaction with uniform bound $\|\Phi(Z)\| \le J$ and max support size $k$ automatically satisfies $\|\Phi\|_\mu < \infty$ uniformly in $|\Lambda|$ for every $\mu > 0$).

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Commun. Math. Phys. 265 (2006), 119–130, Section 2, equation (1). <https://doi.org/10.1007/s00220-006-1556-1>
