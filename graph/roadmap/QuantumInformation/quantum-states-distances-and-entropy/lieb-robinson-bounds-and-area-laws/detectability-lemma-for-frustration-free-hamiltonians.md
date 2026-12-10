# Detectability lemma for frustration-free local Hamiltonians

For a frustration-free projector Hamiltonian $H = \sum_{i=1}^m Q_i$ with spectral gap $\gamma > 0$ in which each projector $Q_i$ fails to commute with at most $g \ge 1$ others, the product $D = \prod_{i=1}^m (I - Q_i)$ (in any ordering, including $L$-layer commuting orderings) fixes the ground space $\mathcal{G} = \ker H$ and satisfies $\|D(I - \Pi_{\mathcal{G}})\| \le \frac{1}{\sqrt{\gamma / g^2 + 1}}$.

Let $H = \sum_{i=1}^m Q_i$ be a frustration-free local Hamiltonian on a finite-dimensional qudit Hilbert space $\mathcal{H}_\Lambda$ where each $Q_i$ is an orthogonal projector ($Q_i^2 = Q_i = Q_i^\dagger$), $\mathcal{G} = \ker(H) = \bigcap_{i=1}^m \ker(Q_i) \neq \{0\}$, and $H$ has spectral gap $\gamma > 0$ above $0$ ($\langle \psi | H | \psi \rangle \ge \gamma \|\psi\|^2$ for all $|\psi\rangle \in \mathcal{G}^\perp$). Let $g \ge 1$ be the maximum number of terms $Q_j$ ($j \neq i$) that fail to commute with any given term $Q_i$ (the *non-commutativity degree*; if the terms partition into $L$ commuting layers, $g$ is bounded by the degree of the interaction graph, with $g \le 2$ and $L = 2$ on a 1D nearest-neighbor chain). For any ordering of $\{1, \dots, m\}$, define the *detectability operator*

$$
D = (I - Q_m)(I - Q_{m-1}) \cdots (I - Q_1).
$$

(Anshu–Arad–Vidick 2016, Lemma 2 and Corollary 3; strengthening Aharonov–Arad–Landau–Vazirani 2009)

**(1) Exact ground-space preservation.** For every $|\Omega\rangle \in \mathcal{G}$, $D |\Omega\rangle = |\Omega\rangle$ (equivalently $D \Pi_{\mathcal{G}} = \Pi_{\mathcal{G}}$).

**(2) Spectral-gap contraction on $\mathcal{G}^\perp$.** On the excited subspace $\mathcal{G}^\perp$ (with orthogonal projector $\Pi_{\mathcal{G}}^\perp = I - \Pi_{\mathcal{G}}$),

$$
\bigl\|D\,\Pi_{\mathcal{G}}^\perp\bigr\| \le \frac{1}{\sqrt{\gamma / g^2 + 1}}, \qquad \text{hence }\bigl\|D^k\,\Pi_{\mathcal{G}}^\perp\bigr\| \le \left(\frac{\gamma}{g^2} + 1\right)^{-k/2} \quad \forall\, k \ge 1.
$$

(In particular, for a 1D nearest-neighbor chain, taking $g = 2$, where $D = P_{\mathrm{odd}} P_{\mathrm{even}}$ has $L = 2$ commuting layers, $\|D\Pi_{\mathcal{G}}^\perp\| \le (1 + \gamma/4)^{-1/2}$.)

## Proof sketch

Let $|\psi\rangle \in \mathcal{G}^\perp$ be a unit vector, and set $|\psi_0\rangle = |\psi\rangle$ and $|\psi_j\rangle = (I - Q_j)|\psi_{j-1}\rangle$ for $j = 1, \dots, m$, so $|\psi_m\rangle = D|\psi\rangle$ and $\sum_{j=1}^m \|Q_j |\psi_{j-1}\rangle\|^2 = 1 - \|D|\psi\rangle\|^2$. Because $Q_i$ commutes with all but at most $g$ subsequent factors $(I - Q_j)$ ($j > i$), telescoping $Q_i |\psi_m\rangle$ back to $Q_i |\psi_i\rangle = 0$ expresses $Q_i |\psi_m\rangle$ as a sum of at most $g$ terms of the form $-Q_i (I - Q_m)\cdots Q_j |\psi_{j-1}\rangle$; applying Cauchy–Schwarz yields $\langle \psi_m | H | \psi_m \rangle \le g^2 \sum_{j=1}^m \|Q_j |\psi_{j-1}\rangle\|^2 = g^2 (1 - \|D|\psi\rangle\|^2)$ (Anshu–Arad–Vidick 2016, Lemma 2). Since $\Pi_{\mathcal{G}}(I - Q_j) = \Pi_{\mathcal{G}}$ for all $j$, $\Pi_{\mathcal{G}} D \Pi_{\mathcal{G}}^\perp = 0$, so $D|\psi\rangle \in \mathcal{G}^\perp$ and $\langle \psi_m | H | \psi_m \rangle \ge \gamma \|D|\psi\rangle\|^2$, giving $\|D|\psi\rangle\|^2 \le \frac{1}{\gamma/g^2 + 1}$ (Corollary 3).

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Sources

- A. Anshu, I. Arad and T. Vidick, *Simple proof of the detectability lemma and spectral gap amplification*, Phys. Rev. B 93 (2016), 205142, Lemma 2 and Corollary 3 (arXiv:1602.01210v3). <https://doi.org/10.1103/PhysRevB.93.205142>
- D. Aharonov, I. Arad, Z. Landau and U. Vazirani, *The detectability lemma and quantum gap amplification*, Proc. 41st Annual ACM STOC (2009), 417–426. <https://doi.org/10.1145/1536414.1536472>
