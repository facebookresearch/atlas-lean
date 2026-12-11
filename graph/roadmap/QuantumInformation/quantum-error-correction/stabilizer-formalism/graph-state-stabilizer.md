# Graph states are stabilizer states

Let `G` be a finite simple graph on the `n` qubits
`Fin n`, with neighbourhoods `N_a = {b | G.Adj a b}`. For each vertex `a`, the correlation
operator `K_a = X_a ∏_{b ∈ N_a} Z_b` (`graphCorr G a`) is an element of the `n`-qubit Pauli
group, and the stabilizer tableau with rows `K_a` (`graphTableau G`) is `(I ∣ Γ)` written by
rows, with `Γ` the adjacency matrix (a definitional unfolding of `graphTableau`). The `K_a`
square to `1`, commute pairwise, and their binary vectors are linearly independent; hence they
generate a stabilizer group (`IsStabilizerGroup`) of order `2 ^ n`, whose joint `+1` eigenspace
is the state space of the tableau. The graph state `|G⟩` (`graphStateVec G`), equivalently the
product `∏_{{a, b} ∈ E} CZ_ab` of one controlled-`Z` gate per edge applied to `|+⟩^{⊗ n}`
(`graphCZ G` applied to `uniform_superposition`), is its chosen normalized stabilizer state (`IsStabilizerState`),
the chosen normalized joint `+1` eigenvector of all `K_a`. The vectors `Z^μ |G⟩`
(`graphZFlipVec G μ`), indexed by `μ ∈ F₂ⁿ`, form a basis of joint eigenvectors; the eigenvalue
of `K_a` on the vector labelled by `μ` is `(-1) ^ μ_a`. Finiteness `|V| = n` is built in by
indexing the qubits by `Fin n`.

## Sources

- M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev. A 69 (2004), 062311, [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130), §II.B, equations (5)–(10) and the text following (7) on the joint eigenbasis.
- M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local Clifford transformations on graph states*, Phys. Rev. A 69 (2004), 022316, [arXiv:quant-ph/0308151](https://arxiv.org/abs/quant-ph/0308151), §§II.A–B (stabilizer generators and column convention).
