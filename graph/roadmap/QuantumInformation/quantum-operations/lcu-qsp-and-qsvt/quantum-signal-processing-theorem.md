# Quantum signal processing (QSP) theorem

A single-qubit product $U_\Phi(x) = e^{i\phi_0 Z}\prod_{k=1}^d W(x)e^{i\phi_k Z}$ has top-left entry $P(x)$ on $[-1, 1]$ for some phases if and only if $P$ has degree at most $d$, parity $d \bmod 2$, and a complementary $Q$ with $|P|^2 + (1 - x^2)|Q|^2 = 1$.

Let $d \ge 0$ be an integer, and for $x \in [-1, 1]$ define the $SU(2)$ signal-rotation matrix

$$
W(x) = \begin{pmatrix} x & i\sqrt{1 - x^2} \\ i\sqrt{1 - x^2} & x \end{pmatrix} = e^{i \arccos(x)\, X}.
$$

For a phase tuple $\Phi = (\phi_0, \phi_1, \dots, \phi_d) \in \mathbb{R}^{d+1}$, define the QSP unitary

$$
U_\Phi(x) = e^{i \phi_0 Z} \prod_{k=1}^{d} \bigl(W(x)\, e^{i \phi_k Z}\bigr).
$$

(Exact pair characterization, Gilyén–Su–Low–Wiebe Theorem 3) There exists $\Phi \in \mathbb{R}^{d+1}$ such that

$$
U_\Phi(x) = \begin{pmatrix} P(x) & i Q(x)\sqrt{1 - x^2} \\ i Q^*(x)\sqrt{1 - x^2} & P^*(x) \end{pmatrix}
$$

for all $x \in [-1, 1]$ if and only if $P, Q \in \mathbb{C}[x]$ satisfy: (i) $\deg(P) \le d$ and $\deg(Q) \le d - 1$ (with $Q = 0$ if $d = 0$); (ii) $P$ has parity $d \bmod 2$ and $Q$ has parity $(d - 1) \bmod 2$; and (iii) $|P(x)|^2 + (1 - x^2)|Q(x)|^2 = 1$ for all $x \in [-1, 1]$.

## Proof sketch

Necessity of (i)–(iii) follows by induction on $d$ using $U_\Phi(x) \in SU(2)$ and the degree/parity update under multiplication by $W(x) e^{i\phi_k Z}$. Sufficiency proceeds by backward induction on $d$: given $(P, Q)$ of degree $d \ge 1$ satisfying (i)–(iii), the leading-coefficient ratio of $P$ and $Q$ fixes a unique angle $\phi_d \in \mathbb{R}$ such that multiplying on the right by $e^{-i\phi_d Z} W(x)^\dagger$ reduces the degrees to at most $d - 1$ and $d - 2$ while preserving parity and unitarity.

## Depends on

- [The Pauli group on $n$ qubits](../../quantum-error-correction/stabilizer-formalism/pauli-group-on-n-qubits.md)
- [Unitary evolution and elementary gates](../../quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- G. H. Low, T. J. Yoder and I. L. Chuang, *Methodology of resonant equiangular composite quantum gates*, Phys. Rev. X 6 (2016), 041067, Theorem 1. <https://doi.org/10.1103/PhysRevX.6.041067>
- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 3). <https://doi.org/10.1145/3313276.3316366>
