# Magic-state distillation

Bravyi and Kitaev's distillation theorems: in the model of Clifford unitaries, preparation of $|0\rangle$, one-qubit Pauli
measurements and adaptive control, in which the choice of each operation is computed from the earlier outcomes by an
efficient classical algorithm, with independent copies of a noisy one-qubit state $\rho$, universal quantum
computation can be simulated efficiently whenever

- $F_T(\rho) = \max_{U} \langle T_{\mathrm{BK}} | U^{*} \rho U | T_{\mathrm{BK}} \rangle^{1/2} > F_T = \big(\tfrac12 (1 + \sqrt{3/7})\big)^{1/2} \approx 0.910$,
  the maximum taken over one-qubit Clifford unitaries $U$ (Theorem 2), or
- $F_H(\rho) = \max_{U} \langle H | U^{*} \rho U | H \rangle^{1/2}$ exceeds a constant $F_H \approx 0.927$ (Theorem 3).

The protocols consume several copies of $\rho$ and output one copy closer to a [magic state](magic-state.md). The
$H$-type protocol uses the [fifteen-qubit code](../small-stabilizer-codes/fifteen-qubit-quantum-reed-muller-code.md) and
its [transversal $T$](../small-stabilizer-codes/transversal-t-preserves-the-fifteen-qubit-code.md); after aligning and
dephasing the input so that it has error $\varepsilon = 1 - F_H(\rho)^2$, one round accepts with probability
$p_s = (1 + 15(1 - 2\varepsilon)^8)/16$, which tends to $1$ only as $\varepsilon \to 0$ (it is about $0.22$ at $\varepsilon = 0.1$),
and the accepted output has error $\varepsilon_{\mathrm{out}} = 35 \varepsilon^3 + O(\varepsilon^4)$.
States inside the stabilizer octahedron give no advantage, and $F_T$ cannot be lowered below
$F_T^{*} = \big(\tfrac12(1 + \sqrt{1/3})\big)^{1/2} \approx 0.888$.

## Expansion

The [five-qubit round](five-to-one-distillation-of-t-type-magic-states.md) and [fifteen-qubit round](fifteen-to-one-distillation-of-h-type-magic-states.md) supply the acceptance probabilities, output-error maps, and thresholds. The [iteration-overhead result](../decoding-and-thresholds-for-surface-and-ldpc-codes/iterated-magic-state-distillation-overhead-and-scaling-exponent.md) accounts for the polylogarithmic raw-state count. For the fifteen-qubit scheme, cubic error suppression and acceptance tending to one give a per-state cost of order $(\log(1/\varepsilon_{\mathrm{out}}))^\gamma$, with $\gamma=\log_3 15$. The [simulation error budget](magic-state-simulation-error-budget.md) gives the required accuracy of order $1/(L\log L)$ for $L$ non-Clifford gates. Combining the per-state cost at that accuracy with the $O(L\log L)$ distilled-state budget gives Section IV's $L(\log L)^{\gamma+1}$ raw-state scaling for the fifteen-qubit scheme.

[Magic-state injection](magic-state-injection.md) supplies the $H$-type gadget. For the $T$-type branch, the [two-copy parity conversion](t-type-parity-phase-ancilla.md) produces the phase ancilla, and the [heralded gate implementation](t-type-phase-gate-implementation.md) realizes $\Lambda(e^{-i\pi/6})$. The remaining prerequisite is a proof that this phase gate together with the Clifford operators is universal.

## Depends on

- [Magic states](magic-state.md)
- [The fifteen-qubit quantum Reed–Muller code](../small-stabilizer-codes/fifteen-qubit-quantum-reed-muller-code.md)
- [Transversal $T$ preserves the fifteen-qubit code](../small-stabilizer-codes/transversal-t-preserves-the-fifteen-qubit-code.md)

## Proof depends on


- [Five-to-one distillation of $T$-type magic states](five-to-one-distillation-of-t-type-magic-states.md)
- [Fifteen-to-one distillation of $H$-type magic states](fifteen-to-one-distillation-of-h-type-magic-states.md)
- [Magic-state injection](magic-state-injection.md): the $H$-type branch
- [Clifford computations with mixtures of stabilizer states are classically simulable](mixtures-of-stabilizer-states-give-no-quantum-advantage.md): the stabilizer octahedron gives no advantage
- [Clifford operations with magic states are universal](clifford-operations-with-magic-states-are-universal.md): universality for the ideal H-type resource
- [Transversal $T$ preserves the fifteen-qubit code](../small-stabilizer-codes/transversal-t-preserves-the-fifteen-qubit-code.md): the logical action used by the $H$-type subroutine
- [Iterated magic-state distillation overhead and polylogarithmic scaling exponent](../decoding-and-thresholds-for-surface-and-ldpc-codes/iterated-magic-state-distillation-overhead-and-scaling-exponent.md)
- [Two T-type magic states yield a phase ancilla](t-type-parity-phase-ancilla.md)
- [Heralded implementation of the minus-pi-over-six phase gate](t-type-phase-gate-implementation.md)
- [Abort and error bounds for budgeted magic-state simulation](magic-state-simulation-error-budget.md)

## Sources


- S. Bravyi and A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*, Phys. Rev. A 71 (2005), 022316, arXiv:quant-ph/0403025, Section I, Theorems 2 and 3, and Sections IV–VI, equations (5)–(6) and (38)–(39).
- S. Bravyi and A. Kitaev, "Universal quantum computation with ideal Clifford gates and noisy ancillas", Phys. Rev. A 71 (2005), 022316, arXiv:quant-ph/0403025v2, Section III, pp. 4–5.

