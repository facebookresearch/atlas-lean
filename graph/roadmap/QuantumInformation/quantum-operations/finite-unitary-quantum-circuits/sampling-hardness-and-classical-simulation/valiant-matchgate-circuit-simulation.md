# Valiant: matchgate circuits are classically simulable

Valiant showed that quantum circuits of nearest-neighbour matchgates, two-qubit gates acting by unitaries of equal determinant on the even- and odd-parity subspaces, have output probabilities computable classically with polynomially many arithmetic operations, by evaluating Pfaffians.

**Theorem (Valiant, 2002; Jozsa–Miyake, 2008).** For $A, B \in U(2)$ with $\det A = \det B$, let the matchgate $G(A, B)$ be the two-qubit unitary acting as $A$ on $\mathrm{span}\{|00\rangle, |11\rangle\}$ and as $B$ on $\mathrm{span}\{|01\rangle, |10\rangle\}$. Let $C$ be a circuit on $n$ qubits in a fixed linear order consisting of $T$ gates $G(A_j, B_j)$, each acting on two adjacent qubits, and given as the list of the entries of the $A_j$ and $B_j$. For $x \in \{0,1\}^n$, a set $S$ of qubits and $y \in \{0,1\}^S$, let $p(y)$ be the probability that measuring the qubits of $S$ in the computational basis after applying $C$ to $|x\rangle$ gives $y$.

(a) *Arithmetic model.* There is a deterministic algorithm that computes $p(y)$ exactly using a number of arithmetic operations ($+, -, \times, \div$ and complex conjugation) on the gate entries that is polynomial in $n$ and $T$.

(b) *Bit model.* If all entries of all $A_j, B_j$ are Gaussian rationals $a + bi$ ($a, b \in \mathbb{Q}$) written in binary, with total bit length $L$, then $p(y)$ is rational and a deterministic Turing machine computes it exactly in time polynomial in $n$, $T$ and $L$.

No exact computation is claimed for gate entries that are arbitrary real or complex numbers without a finite description.

## Expansion

Valiant represents each matchgate by a planar weighted graph whose perfect-matching polynomials reproduce its matrix entries, so that the amplitudes of the whole circuit are Pfaffians; that the unitary matchgates on two inputs and two outputs are exactly the gates $G(A, B)$ with $\det A = \det B$ is the formulation used by Jozsa and Miyake. An equivalent route, due to Knill and to Terhal and DiVincenzo, uses the Jordan–Wigner transformation: a nearest-neighbour $G(A, B)$ acts on the $2n$ Majorana operators by a real orthogonal $2n \times 2n$ matrix whose entries are quadratic in the gate entries, so the output covariance matrix is obtained from that of $|x\rangle$ by $T$ such matrix products, and the probability of a multi-qubit outcome is a product of conditional probabilities, each a ratio of Pfaffians of matrices built from the covariance matrix (Wick's theorem). All steps use only field operations and conjugation, giving (a). For (b), the entries of the products of rotation matrices and the Pfaffian minors arising in the elimination are polynomials of degree $O(T)$ in the gate entries, hence rationals of bit length polynomial in $n$, $T$ and $L$, and a Pfaffian of such a matrix is computable exactly in polynomial time by fraction-free elimination.

Key unstated prerequisites needed before this node is ready for formalization:

- Pfaffians, perfect matchings of planar graphs and Kasteleyn's theorem, or alternatively Pfaffian evaluation by elimination with exact rational arithmetic.
- Matchgates and their characterization as the gates $G(A, B)$ with $\det A = \det B$, or the Jordan–Wigner map from nearest-neighbour $G(A, B)$ to fermionic Gaussian unitaries.
- Wick's theorem expressing projector expectations in fermionic Gaussian states as Pfaffians, and the corresponding covariance update after conditioning on a measurement outcome.
- Bit-length bounds for exact rational arithmetic in products of matrices and in fraction-free Pfaffian elimination.

## Depends on

- [Holant problems and planar matchgate signatures](../../../../TheoryOfComputation/counting-complexity/counting-dichotomies-and-holographic-methods/holant-problems-and-matchgates.md)
- [Jordan–Wigner transformation](../../../../ComputerScience/quantum-algorithms/fermion-to-qubit-encodings/jordan-wigner-transformation.md)

## Proof depends on

- [Holant problems and planar matchgate signatures](../../../../TheoryOfComputation/counting-complexity/counting-dichotomies-and-holographic-methods/holant-problems-and-matchgates.md)
- [Jordan–Wigner transformation](../../../../ComputerScience/quantum-algorithms/fermion-to-qubit-encodings/jordan-wigner-transformation.md)

## Sources

- L. G. Valiant, “Quantum Circuits That Can Be Simulated Classically in Polynomial Time”, *SIAM Journal on Computing* 31(4) (2002), 1229–1254, [doi:10.1137/s0097539700377025](https://doi.org/10.1137/s0097539700377025) (main simulation theorem for circuits of matchgates on adjacent qubits).
- R. Jozsa and A. Miyake, “Matchgates and classical simulation of quantum circuits”, *Proceedings of the Royal Society A* 464(2100) (2008), 3089–3106, [doi:10.1098/rspa.2008.0189](https://doi.org/10.1098/rspa.2008.0189) (Eq. (1) and Section 3 for the $G(A, B)$ form of unitary matchgates; Theorem 1 for the nearest-neighbour simulation via Gaussian operations, Sections 4–5).
