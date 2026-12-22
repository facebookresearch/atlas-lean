# Accepting projector of a fixed verifier

For an input `x`, `m` witness qubits, `a`
ancilla qubits and a list of gates on the register of `N = |x| + m + a` qubits, with circuit
matrix `V`, this is the matrix `V† Π_out V`. Here `Π_out` is the projector onto the basis states
whose output qubit is `1`, the output qubit being qubit `0`, the least significant bit of the
basis index; the input occupies the `|x|` low-order qubits, so for a nonempty input this is
the first input qubit. For `N = 0` there is no output wire, and `Π_out` and this matrix are
zero. The gate list is arbitrary; the matrix is an orthogonal projector when `V` is unitary,
as it is for a verifier whose gates are all well-formed.

Marriott and Watrous fix the input `x` in the verifier circuit `A_x`, a unitary on the message
and work-space registers only, and measure `{Π₀, Π₁}` after applying it, where `Π₁` is the
projector onto the states whose output qubit is `1`. Pulled back through the unitary, their
acceptance test is the projector `A_x† Π₁ A_x` on the message and work-space registers. Here
the input has its own register, on which the circuit may act.

## Sources

- C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3, equation (2).
