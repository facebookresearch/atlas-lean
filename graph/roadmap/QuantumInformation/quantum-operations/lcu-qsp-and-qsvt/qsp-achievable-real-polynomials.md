# Real polynomials achievable by quantum signal processing

Every real polynomial of degree at most $d$, parity $d \bmod 2$ and absolute value at most $1$ on $[-1, 1]$ is the real part of the top-left entry of some QSP product.

Let $d \ge 0$ be an integer, and for $x \in [-1, 1]$ define the $SU(2)$ signal-rotation matrix

$$
W(x) = \begin{pmatrix} x & i\sqrt{1 - x^2} \\ i\sqrt{1 - x^2} & x \end{pmatrix} = e^{i \arccos(x)\, X}.
$$

For a phase tuple $\Phi = (\phi_0, \phi_1, \dots, \phi_d) \in \mathbb{R}^{d+1}$, define the QSP unitary

$$
U_\Phi(x) = e^{i \phi_0 Z} \prod_{k=1}^{d} \bigl(W(x)\, e^{i \phi_k Z}\bigr).
$$

(Achievable real polynomials) For any real polynomial $P_{\mathrm{Re}} \in \mathbb{R}[x]$ of degree at most $d$, parity $d \bmod 2$, and $|P_{\mathrm{Re}}(x)| \le 1$ on $[-1, 1]$, there exist $P, Q \in \mathbb{C}[x]$ and $\Phi \in \mathbb{R}^{d+1}$ such that, for all $x \in [-1, 1]$,

$$
U_\Phi(x) = \begin{pmatrix} P(x) & i Q(x)\sqrt{1 - x^2} \\ i Q^*(x)\sqrt{1 - x^2} & P^*(x) \end{pmatrix} \quad\text{and}\quad \operatorname{Re}(P(x)) = P_{\mathrm{Re}}(x).
$$

## Proof sketch

Construct a complementary pair $(P, Q)$ from $1 - P_{\mathrm{Re}}(x)^2 \ge 0$ on $[-1, 1]$ using the Fejér–Riesz spectral factorization theorem, and apply the QSP characterization.

## Depends on

- [Quantum signal processing (QSP) theorem](quantum-signal-processing-theorem.md)

## Proof depends on

- [Quantum signal processing (QSP) theorem](quantum-signal-processing-theorem.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 5 with $\tilde{Q} = 0$, together with Theorem 3). <https://doi.org/10.1145/3313276.3316366>
