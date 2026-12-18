# Horodecki–Oppenheim–Winter: quantum state merging and negative conditional entropy

Horodecki, Oppenheim and Winter showed that the optimal entanglement cost of merging Alice's share of many copies of a pure tripartite state into Bob's laboratory by local operations and classical communication equals the conditional entropy, and that negative conditional entropy yields entanglement.

**Theorem (Horodecki–Oppenheim–Winter, 2005/2007).** Let $|\psi\rangle_{ABR}$ be a pure state shared by Alice ($A$), Bob ($B$) and a reference $R$. State merging transfers $A$ to Bob, i.e. transforms $|\psi\rangle^{\otimes n}_{ABR}$ into a state $\varepsilon_n$-close to $|\psi\rangle^{\otimes n}_{B'BR}$ with $B'$ held by Bob, using local operations, classical communication and maximally entangled states. The optimal asymptotic rate of entanglement consumption, with $\varepsilon_n \to 0$, equals the conditional von Neumann entropy

$$
S(A|B)_{\psi} = S(AB)_{\psi} - S(B)_{\psi}.
$$

When $S(A|B) < 0$, merging is possible without prior entanglement and leaves the parties with $-S(A|B)$ ebits per copy; the classical communication cost is $I(A : R)_\psi$ bits per copy.

## Expansion

Alice applies a random unitary to her typical subspace and performs a measurement with about $2^{n I(A:R)}$ outcomes onto random subspaces; the decoupling inequality shows that, for most outcomes, the reference becomes nearly decoupled from Alice's remaining system, so by Uhlmann's theorem Bob can recover the purification by a local isometry, leaving residual entanglement whose amount is $-S(A|B)$ per copy when positive. The converse uses monotonicity of entanglement under LOCC.

Key unstated prerequisites needed before this node is ready for formalization:

- Conditional von Neumann entropy and typical subspaces.
- The decoupling inequality via random unitaries and Uhlmann's theorem.
- LOCC and entanglement monotones for the converse.

## Depends on

- [Concavity of quantum conditional entropy](../entropic-inequalities-and-recovery/concavity-of-quantum-conditional-entropy.md)
- [Local operations and classical communication (LOCC) and separable operations](../entanglement-distillation-cost-and-locc/local-operations-and-classical-communication-locc.md)

## Proof depends on

- [Concavity of quantum conditional entropy](../entropic-inequalities-and-recovery/concavity-of-quantum-conditional-entropy.md)
- [Local operations and classical communication (LOCC) and separable operations](../entanglement-distillation-cost-and-locc/local-operations-and-classical-communication-locc.md)

## Sources

- M. Horodecki, J. Oppenheim and A. Winter, “Partial quantum information”, *Nature* 436(7051) (2005), 673–676, [doi:10.1038/nature03909](https://doi.org/10.1038/nature03909) (main theorem of the Nature letter, with full proofs in the Communications in Mathematical Physics paper).
- M. Horodecki, J. Oppenheim and A. Winter, “Quantum State Merging and Negative Information”, *Communications in Mathematical Physics* 269(1) (2006), 107–136, [doi:10.1007/s00220-006-0118-x](https://doi.org/10.1007/s00220-006-0118-x).
