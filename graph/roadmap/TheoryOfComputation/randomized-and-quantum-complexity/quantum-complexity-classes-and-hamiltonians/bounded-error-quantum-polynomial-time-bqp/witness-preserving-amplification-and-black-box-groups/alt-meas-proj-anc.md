# Input and ancilla projector of a fixed verifier

For an input `x`, `m` witness qubits
and `a` ancilla qubits, on the register of `|x| + m + a` qubits holding the input on the `|x|`
low-order qubits of the basis index, the witness on the next `m` and the ancillas on the `a`
high-order qubits, this is the projector `|x⟩⟨x| ⊗ I_W ⊗ |0^a⟩⟨0^a|` onto the states whose
input register is in `|x⟩` and whose ancillas are all zero. It is `E E†` for the isometry `E`
sending a witness `w` to `|x⟩|w⟩|0^a⟩`. For an empty input it is `I_W ⊗ |0^a⟩⟨0^a|`.

Marriott and Watrous fix the input in the verifier, so their register holds only the message
and the work space, and their projector `Δ₁ = I ⊗ |0^a⟩⟨0^a|` tests only that the work space
is in its all-zero state. This projector also tests that the input register is in `|x⟩`.

## Sources

- C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3, equation (2).
