# Shor's quantum circuit for the elliptic-curve discrete logarithm problem

Given $P, Q \in E(\mathbb{F}_p)$ with $Q = [d]P$ in a cyclic subgroup of known prime order $r$, Shor's quantum ECDLP circuit prepares a superposition over $(k, \ell) \in \{0, \dots, 2^m-1\}^2$, evaluates $[k]P + [\ell]Q$ via $2m$ controlled point additions, and applies the inverse QFT to sample linear relations revealing $d \bmod r$.

Let $E/\mathbb{F}_p$ be an elliptic curve over an $n$-bit prime field ($p > 3$), let $P \in E(\mathbb{F}_p)$ be a point of known prime order $r$ ($r < 2^m$ with $m = n + 1$), and let $Q = [d]P$ for an unknown secret scalar $d \in \{0, \dots, r - 1\}$.

**Shor's quantum circuit for ECDLP** proceeds as follows (using Griffiths–Niu semiclassical QFT to reuse a single control qubit across all $2m$ iterations):

1. Precompute classically the $2m$ points $P_j = [2^j]P$ and $Q_j = [2^j]Q$ ($0 \le j < m$).
2. Initialize the elliptic-curve accumulator register to a random shift point $R \in E(\mathbb{F}_p)$ (avoiding the point at infinity along the controlled-addition trajectory with overwhelming probability).
3. For $j = 0, \dots, m - 1$, prepare a control qubit in $|+\rangle$, apply the controlled addition $U_{+P_j}$ into the accumulator register, and measure the control qubit in the adaptive semiclassical Fourier basis to obtain bit $k_j$; repeat for $Q_j$ ($0 \le j < m$) to obtain bits $\ell_j$.
4. From the measured pair $(k, \ell) \in \{0, \dots, 2^m - 1\}^2$ (concentrated near the subgroup $\{(k, \ell) : k + d\ell \equiv 0 \pmod{r}\}$), classical post-processing recovers $d \bmod r$ in polynomial time with constant probability per run.

## Depends on

- [Reversible controlled elliptic-curve point addition circuit over prime fields](reversible-elliptic-curve-point-addition.md)
- [Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform](../semiclassical-single-qubit-iterative-qft.md)
- [Elliptic-curve discrete logarithm problem](../../../../ComputerScience/cryptography/public-key/elliptic-curve-cryptography/elliptic-curve-discrete-logarithm-problem.md)

## Proof depends on

None.

## Sources

- P. W. Shor, "Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer", *SIAM Journal on Computing* **26** (1997), 1484–1509, [doi:10.1137/S0097539795293172](https://doi.org/10.1137/S0097539795293172), Section 6.
- M. Roetteler, M. Naehrig, K. M. Svore, and K. Lauter, "Quantum resource estimates for computing elliptic curve discrete logarithms", in *ASIACRYPT 2017*, LNCS 10625, Springer, 2017, pp. 241–270, [doi:10.1007/978-3-319-70697-9_9](https://doi.org/10.1007/978-3-319-70697-9_9) (arXiv:1706.06752v3, Section 2).
