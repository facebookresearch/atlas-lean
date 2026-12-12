# Klartag–Regev: one-way quantum communication exponentially stronger than two-way classical

Klartag and Regev showed that the Vector in Subspace problem, in the ideal model with exact real inputs, has a one-way quantum protocol with $O(\log n)$ qubits, while every two-way randomized classical protocol needs $\Omega(n^{1/3})$ bits.

**Theorem (Klartag–Regev, 2011).** Let $n$ be even. In the Vector in Subspace problem $\mathrm{VSP}_n$, Alice holds a unit vector $u \in \mathbb{R}^n$ and Bob holds a linear subspace $H \subseteq \mathbb{R}^n$ of dimension $n/2$, under the promise that $u \in H$ or $u \in H^{\perp}$; Bob must decide which. Inputs are exact real vectors and subspaces, and protocols are arbitrary functions of them (ideal communication model).

1. (Quantum.) There is a one-way quantum protocol with $\lceil \log_2 n \rceil$ qubits that is always correct. Alice sends the exact state $\sum_{i=1}^n u_i |i\rangle$, padded with zero amplitudes to a power-of-two dimension. Bob applies the exact two-outcome projective measurement $\{P_H, I - P_H\}$, with $P_H$ the orthogonal projector onto $H$ embedded in the padded space, and answers "$u \in H$" exactly when the outcome is $P_H$.
2. (Classical.) Every two-way public-coin randomized classical protocol that answers correctly with probability at least $2/3$ on every promise input communicates $\Omega(n^{1/3})$ bits.

## Expansion

Correctness of (1) is immediate: the outcome $P_H$ has probability $\|P_H u\|^2$, which is $1$ if $u \in H$ and $0$ if $u \in H^\perp$. For (2) one bounds, in the same ideal model, the advantage of large rectangles $A \times \mathcal{B}$ of inputs under the hard distribution. There $H$ is a uniformly random $n/2$-dimensional subspace, and $u$ is uniform on the unit sphere of $H$ or of $H^\perp$, each with probability $1/2$. The key estimate is a concentration statement on the sphere: if $A \subseteq S^{n-1}$ has measure at least $e^{-t}$ with $t$ a small multiple of $n^{1/3}$, then for $u$ uniform in $A$ and a random subspace $H$, the squared norm $\|P_H u\|^2$ is close to $1/2$ with high probability. It is proved by hypercontractivity estimates. A protocol with $c$ bits partitions the inputs into $2^c$ rectangles, giving $c = \Omega(n^{1/3})$.

Key unstated prerequisites needed before this node is ready for formalization:

- The ideal model of communication with real-valued inputs, and the rectangle and discrepancy-type bounds for two-way randomized protocols via Yao's principle.
- Concentration of measure and hypercontractivity on the sphere and on random subspaces.
- The exact amplitude encoding of a real unit vector into $\lceil \log_2 n \rceil$ qubits.

## Depends on

- [Holevo's theorem](../holevo-s-theorem.md)

## Proof depends on

- [Holevo's theorem](../holevo-s-theorem.md)

## Sources

- B. Klartag and O. Regev, “Quantum one-way communication can be exponentially stronger than classical communication”, *Proceedings of the forty-third annual ACM symposium on Theory of computing* (2011), 31–40, [doi:10.1145/1993636.1993642](https://doi.org/10.1145/1993636.1993642) (main theorem, the $\Omega(n^{1/3})$ two-way randomized lower bound for the Vector in Subspace problem, with the hypercontractive sphere estimate and the one-way quantum protocol stated in the introduction).
