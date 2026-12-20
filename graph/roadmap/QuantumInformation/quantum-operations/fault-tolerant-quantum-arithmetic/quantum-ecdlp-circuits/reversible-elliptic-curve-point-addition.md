# Reversible controlled elliptic-curve point addition circuit over prime fields

Given a short Weierstrass curve $E/\mathbb{F}_p: y^2 = x^3 + ax + b$ ($p > 3$) and a classical constant point $P_0 = (x_0, y_0) \in E(\mathbb{F}_p)$, a reversible controlled point-addition circuit maps $|c\rangle|x, y\rangle|0\rangle \mapsto |c\rangle|(x, y) + c P_0\rangle|0\rangle$ in place using reversible modular addition, multiplication, and inversion.

Let $p > 3$ be an $n$-bit prime, let $E/\mathbb{F}_p : y^2 = x^3 + ax + b$ ($4a^3 + 27b^2 \not\equiv 0 \pmod{p}$) be an elliptic curve, and let $P_0 = (x_0, y_0) \in E(\mathbb{F}_p) \setminus \{O\}$ be a classically known point.

A **reversible controlled elliptic-curve point addition circuit** $U_{+P_0}$ is a unitary over Toffoli, CNOT, and X gates acting on a control qubit $|c\rangle$, two $n$-qubit affine coordinate registers $|x\rangle|y\rangle$, and clean ancilla qubits $|0\rangle^{\otimes a}$ such that for every point $Q = (x, y) \in E(\mathbb{F}_p) \setminus \{O, \pm P_0\}$:

$$
U_{+P_0} |c\rangle |x, y\rangle |0\rangle^{\otimes a} = \begin{cases} |0\rangle |x, y\rangle |0\rangle^{\otimes a} & \text{if } c = 0, \\ |1\rangle |x_3, y_3\rangle |0\rangle^{\otimes a} & \text{if } c = 1, \end{cases}
$$

where $\lambda = (y - y_0)(x - x_0)^{-1} \bmod p$, $x_3 = \lambda^2 - x - x_0 \bmod p$, and $y_3 = \lambda(x_0 - x_3) - y_0 \bmod p$.

Using Roetteler–Naehrig–Svore–Lauter's in-place affine-coordinate schedule (computing $(x - x_0, y - y_0)$ in place, invoking one reversible modular inversion and two modular multiplications/squarings, and uncomputing the slope $\lambda$ via $(y_0 + y_3)(x_0 - x_3)^{-1} = \lambda$), the generic addition circuit requires $9n + 2\lceil \log_2 n \rceil + 10$ qubits total and $O(n^2 \log n)$ Toffoli gates (with exceptional cases $Q \in \{O, \pm P_0\}$ occurring with negligible $O(1/p)$ amplitude in Shor's uniform superposition or handled by extra flag qubits).

## Depends on

- [Reversible quantum modular inversion via the binary extended Euclidean algorithm](reversible-modular-inversion-kaliski.md)

## Proof depends on

None.

## Sources

- M. Roetteler, M. Naehrig, K. M. Svore, and K. Lauter, "Quantum resource estimates for computing elliptic curve discrete logarithms", in *ASIACRYPT 2017*, Lecture Notes in Computer Science 10625, Springer, 2017, pp. 241–270, [doi:10.1007/978-3-319-70697-9_9](https://doi.org/10.1007/978-3-319-70697-9_9) (arXiv:1706.06752v3, Section 4).
- J. Proos and C. Zalka, "Shor's discrete logarithm quantum algorithm for elliptic curves", *Quantum Information & Computation* **3** (2003), 317–344, [doi:10.26421/QIC3.4-3](https://doi.org/10.26421/QIC3.4-3).
