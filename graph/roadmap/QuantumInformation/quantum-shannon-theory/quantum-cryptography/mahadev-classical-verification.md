# Mahadev: classical verification of quantum computations

Mahadev gave a four-message interactive argument by which a classical probabilistic polynomial-time verifier checks any BQP computation performed by an efficient quantum prover, assuming quantum hardness of learning with errors, with completeness $1 - \mathrm{negl}$ and soundness $3/4 + \mathrm{negl}$.

**Theorem (Mahadev, 2018/2022).** Assume that the learning with errors problem, with the parameters fixed in the paper, cannot be solved by quantum polynomial-time algorithms except with negligible probability. Let $L \in \mathrm{BQP}$. There is a four-message protocol between a classical verifier and a quantum prover with the following properties. On input $x$, both parties use a security parameter $\lambda$ polynomially related to $|x|$ (for instance $\lambda = |x|$). The verifier runs in classical probabilistic time polynomial in $|x|$ and $\lambda$, and the honest prover in quantum polynomial time. Write $\mathrm{negl}(\lambda)$ for a function that is eventually below $\lambda^{-c}$ for every $c$.

1. (Completeness.) For every $x \in L$, the honest prover makes the verifier accept with probability at least $1 - \mathrm{negl}(\lambda)$.
2. (Computational soundness.) For every $x \notin L$ and every quantum polynomial-time prover, the verifier accepts with probability at most $3/4 + \mathrm{negl}(\lambda)$.

## Expansion

The verifier reduces $L$ to estimating the energy of a 2-local Hamiltonian with $XZ$-type terms on a history state, by Kitaev's construction with Biamonte–Love terms. Estimating that energy needs only standard- and Hadamard-basis measurements of a state the prover holds. The measurement protocol uses trapdoor claw-free function families built from learning with errors. The verifier sends function keys, the prover commits to each qubit of its state by an image $y$, and the verifier then asks for either a standard-basis opening or a Hadamard-basis outcome. The adaptive hardcore bit property implies that the prover's answers are consistent with measurements of a single underlying quantum state. Soundness follows by combining this with the energy gap of the Hamiltonian. Reducing the error below $3/4$ needs a separate repetition argument against stateful provers, which is not part of this node.

Key unstated prerequisites needed before this node is ready for formalization:

- Trapdoor claw-free function families with the adaptive hardcore bit property, constructed from learning with errors with the paper's parameters.
- QMA-completeness of $XZ$ local Hamiltonians and the reduction of BQP verification to energy estimation on history states.
- Computational indistinguishability against quantum polynomial-time adversaries, and negligible functions of the security parameter.

## Depends on

- [Trapdoor claw-free function families](../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/unstructured-verifiable-quantum-advantage/trapdoor-claw-free-function-families.md)
- [History-state completeness bound](../../../TheoryOfComputation/randomized-and-quantum-complexity/history-state-completeness-bound.md)

## Proof depends on

- [Trapdoor claw-free function families](../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/unstructured-verifiable-quantum-advantage/trapdoor-claw-free-function-families.md)
- [History-state completeness bound](../../../TheoryOfComputation/randomized-and-quantum-complexity/history-state-completeness-bound.md)

## Sources

- U. Mahadev, “Classical Verification of Quantum Computations”, *SIAM Journal on Computing* 51(4) (2022), 1172–1229, [doi:10.1137/20m1371828](https://doi.org/10.1137/20m1371828) (main theorem: the verification protocol with completeness $1 - \mathrm{negl}$ and soundness $3/4 + \mathrm{negl}$).
- U. Mahadev, “Classical Verification of Quantum Computations”, author version, [arXiv:1804.01082](https://arxiv.org/abs/1804.01082) (Protocol 7.5 and Theorem 7.6).
