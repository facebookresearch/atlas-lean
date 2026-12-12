# No-fast-forwarding theorem for sparse Hamiltonian simulation

Simulating arbitrary $2$-sparse Hamiltonians with $\|H\| \le 1$ for time $t$ to constant accuracy requires $\Omega(t)$ oracle queries: there is no fast-forwarding.

Let $H$ be a $2$-sparse Hermitian matrix of dimension $N \ge 2$ with $\|H\| \le 1$, accessed via standard sparse-matrix entry and location oracles, and let $t > 0$ and $\varepsilon \in (0, 1/4)$.

(Berry–Ahokas–Cleve–Sanders 2007, Theorem 3) Any quantum algorithm that simulates $e^{-itH}$ to operator-norm (or state-trace-distance) error at most $1/4$ on all $2$-sparse Hamiltonians with $\|H\| \le 1$ must make $\Omega(t)$ oracle queries to $H$.

## Proof sketch

Reduce computing the parity of $N$ input bits $x_1, \dots, x_N \in \{0, 1\}$—which requires $\lceil N/2 \rceil$ quantum queries (Beals–Buhrman–Cleve–Mosca–de Wolf 2001 / adversary bound)—to simulating a $2$-sparse $2(N+1) \times 2(N+1)$ hopping Hamiltonian $H_x$ on two parallel chains whose edges cross between the two chains at column $j$ when $x_j = 1$ and stay parallel when $x_j = 0$, with couplings $J_j = \frac{\sqrt{j(N+1-j)}}{N+1}$ (normalized so $\|H_x\| \le 1$). Exact perfect state transfer propagates $|0, 0\rangle$ across the chain in time $t = \frac{\pi(N+1)}{2}$ into $|N, x_1 \oplus \cdots \oplus x_N\rangle$, reading out the parity of $x$ in one measurement; thus any $o(t)$-query simulation would compute $N$-bit parity in $o(N)$ queries, contradiction.

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](hamiltonian-simulation-problem.md)
- [Bounded-error query complexity `Q_ε(f)`](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/query-complexity.md)

## Proof depends on

- [Polynomial method for quantum query complexity](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/polynomial-method-bounds-on-quantum-query-complexity.md)

## Sources

- D. W. Berry, G. Ahokas, R. Cleve and B. C. Sanders, *Efficient quantum algorithms for simulating sparse Hamiltonians*, Commun. Math. Phys. 270 (2007), 359–371, Theorem 3. <https://doi.org/10.1007/s00220-006-0150-x>
