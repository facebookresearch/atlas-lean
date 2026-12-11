# Quantum $\varepsilon$-error hitting time is the square root of the classical one

For a reversible Markov chain with positive eigenvalues, the quantum $\varepsilon$-error hitting time of a state is the square root of its classical $\varepsilon$-error hitting time.

Let $P$ be an ergodic reversible Markov chain on a finite state space $X$ whose eigenvalues are all positive (if not, Magniez, Nayak, Richter and Santha replace $P$ by $\gamma P + (1 - \gamma) I$ for any $\gamma < 1/2$), let $z \in X$, and let $0 < \varepsilon < 1$. Let $\mathrm{QHT}_\varepsilon(P, z)$ be the quantum $\varepsilon$-error $z$-hitting time of $P$ and $\mathrm{HT}_\varepsilon(P, z)$ the classical $\varepsilon$-error hitting time of $z$ from the stationary distribution (Magniez–Nayak–Richter–Santha, §3.2 and §2, in the numbering of arXiv:0808.0084).

(Magniez–Nayak–Richter–Santha 2012, Theorem 3.17)

$$
\mathrm{QHT}_\varepsilon(P, z) = \sqrt{\mathrm{HT}_\varepsilon(P, z)}.
$$

## Proof sketch

Write the stationary vector restricted to $X \setminus \{z\}$ in the eigenbasis of $P$ with row and column $z$ removed: its eigenvalues $\cos \theta_j$ give walk phases $\pm \theta_j$, so the quantum hitting-time random variable is the square root of the classical one.

## Depends on

- [Szegedy quantum walk operator](szegedy-quantum-walk-operator.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](szegedy-spectral-mapping-theorem.md)

## Sources

- F. Magniez, A. Nayak, P. C. Richter and M. Santha, *On the hitting times of quantum versus random walks*, Algorithmica 63 (2012), 91–116, Theorem 3.17 (numbered as in arXiv:0808.0084). <https://doi.org/10.1007/s00453-011-9521-6>
