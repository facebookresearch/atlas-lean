# No relativizing quantum linear systems algorithm beats linear condition-number scaling

No relativizing quantum algorithm solves sparse quantum linear systems in time $\kappa^{1-\delta}\,\mathrm{poly}\log(N)$ for any $\delta > 0$, and such an algorithm in general would give $\mathrm{BQP} = \mathrm{PSPACE}$.

Let $\kappa \ge 2$ and consider the quantum linear systems problem: given an $O(1)$-sparse $N \times N$ Hermitian matrix $A$ with condition number $\le \kappa$ and $|b\rangle = |0\rangle$, estimate $\langle x | M | x \rangle$ to constant additive error $1/3$ for a local measurement $M$, where $|x\rangle = A^{-1}|b\rangle / \|A^{-1}|b\rangle\|$.

(Harrow–Hassidim–Lloyd 2009, equations (6)–(8); arXiv:0811.3171v3, Theorem 4)

Given black-box access to $T$ gates of an arbitrary quantum circuit $U_T \cdots U_1$ on $n$ qubits, there exists an explicit $O(1)$-sparse Feynman–Kitaev clock-encoded linear system of size $N = \Theta(T \cdot 2^n)$ with condition number $\kappa = \Theta(T)$ whose solution state $|x\rangle$ has $\Omega(1)$ overlap with the final circuit state $U_T \cdots U_1 |0^n\rangle$. Consequently, any $O(\kappa^{1-\delta})$-time quantum linear system solver would simulate arbitrary $T$-gate black-box quantum circuits in $O(T^{1-\delta})$ queries, violating the $\Omega(T)$ query lower bound for $T$-step sequential computation (e.g., $T$-bit parity).

## Proof sketch

Given a $T$-gate circuit $U_1, \dots, U_T$ on $n$ qubits, form the padded $3T$-step circuit $V_1, \dots, V_{3T}$ where $V_t = U_t$ for $1 \le t \le T$, $V_t = I$ for $T + 1 \le t \le 2T$ (holding the final output state across $T$ identity steps), and $V_t = U_{3T + 1 - t}^\dagger$ for $2T + 1 \le t \le 3T$. Define the sparse block-shift operator $B = \sum_{t=1}^{3T} |t\rangle\langle t - 1| \otimes V_t$ (with clock states $|0\rangle, \dots, |3T\rangle$) and set $A = I - e^{-1/T} B$ (embedded in its Hermitian dilation). Its Neumann series $A^{-1}|0\rangle|0^n\rangle = \sum_{t=0}^{3T} e^{-t/T} |t\rangle \otimes (V_t \cdots V_1 |0^n\rangle)$ places constant total squared norm $\sum_{t=T}^{2T} e^{-2t/T} / \sum_{t=0}^{3T} e^{-2t/T} = \Omega(1)$ on the plateau $T \le t \le 2T$ carrying the exact output state $U_T \cdots U_1 |0^n\rangle$, while $\|A\| \le 2$ and $\|A^{-1}\| \le \sum_{t=0}^{3T} e^{-t/T} = O(T)$, giving condition number $\kappa(A) = \Theta(T)$. Measuring the clock register and output qubit reads out the circuit decision with $\Omega(1)$ probability, proving both the $\Omega(\kappa)$ lower bound and $\mathrm{BQP}$-hardness.

## Depends on

- [Harrow–Hassidim–Lloyd (HHL) quantum linear systems algorithm](hhl-quantum-linear-systems-algorithm.md)
- [Bounded-error query complexity `Q_ε(f)`](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/query-complexity.md)

## Proof depends on

- [Ambainis adversary bound for bit queries](../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/ambainis-relational-adversary-bound/query-lower-bound.md)

## Sources

- A. W. Harrow, A. Hassidim and S. Lloyd, *Quantum algorithm for linear systems of equations*, Phys. Rev. Lett. 103 (2009), 150502 (full version arXiv:0811.3171v3, Section 3 and Theorem 4). <https://doi.org/10.1103/PhysRevLett.103.150502>
