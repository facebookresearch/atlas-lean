# Gottesman–Irani: translationally invariant 1D Hamiltonians are $\mathrm{QMA}_{\mathrm{EXP}}$-complete

Gottesman and Irani showed that estimating the ground energy of a fixed translationally invariant nearest-neighbour Hamiltonian on a chain, with only the chain length given in binary, is complete for the exponential-time analogue of QMA; the classical analogue is tiling an $N \times N$ grid with fixed corner tiles, which is NEXP-complete.

**Theorem (Gottesman–Irani, 2009).** (a) *Quantum.* The problem 1-DIM TIH has as fixed parameters a finite local dimension $d$, a Hermitian operator $H_1$ on $\mathbb{C}^d \otimes \mathbb{C}^d$ specified with a constant number of bits, and two polynomials $p, q$. Its input is a positive integer $N$ in binary. Let $H^{(N)} = \sum_{i=1}^{N-1} (H_1)_{i,i+1}$ on a chain of $N$ particles with open boundary conditions; the promise is that the ground energy of $H^{(N)}$ is at most $p(N)$ or at least $p(N) + 1/q(N)$, and the task is to decide which. For every choice of parameters 1-DIM TIH is in $\mathrm{QMA}_{\mathrm{EXP}}$, and there is a choice of $(d, H_1, p, q)$ for which it is $\mathrm{QMA}_{\mathrm{EXP}}$-hard under polynomial-time reductions; here $\mathrm{QMA}_{\mathrm{EXP}}$ is defined like $\mathrm{QMA}$ with a quantum Turing machine verifier, witnesses of $O(2^{|x|^k})$ qubits and running time $O(2^{|x|^k})$ for some constant $k$, and completeness and soundness $2/3$ and $1/3$. The same holds with periodic boundary conditions.

(b) *Classical.* In TILING, the fixed parameters are a finite tile set $T$ with a designated tile $t_1$, and horizontal and vertical adjacency relations $\mathcal{H}, \mathcal{V} \subseteq T \times T$; the input is $N$ in binary, and the question is whether the $N \times N$ grid has a tiling respecting $\mathcal{H}$ and $\mathcal{V}$ with $t_1$ in all four corners. TILING is in $\mathrm{NEXP}$ for every choice of parameters and is $\mathrm{NEXP}$-hard for some choice, hence $\mathrm{NEXP}$-complete. By contrast, the one-dimensional tiling problem is in $\mathrm{P}$.

## Expansion

Because the interaction is fixed, the instance must be encoded in $N$ itself. For (a), the ground state is a history state of a process driven by local translationally invariant transition rules: a binary-counter Turing machine runs for $N - 3$ steps and leaves a string of length $\Theta(N^{1/k})$ encoding the instance; a fixed quantum Turing machine verifier, with a quantum witness of length $\Theta(N)$, then runs on that string; and a final energy term penalizes rejection, with the rejection penalty inverse polynomial in $N$. A clock built into the local states keeps the history steps orthogonal and controls the length of the computation. For (b), the corner tiles create a border along which special rules act on the top and bottom rows, and two layers of tiles carry a binary counter and a nondeterministic Turing machine respectively. In one dimension a fixed tile set gives a finite automaton over a unary length, so existence of a tiling of length $N$ can be decided in time polynomial in $\log N$ by Boolean matrix powering.

Key unstated prerequisites needed before this node is ready for formalization:

- $\mathrm{QMA}_{\mathrm{EXP}}$, $\mathrm{NEXP}$ and reductions whose input is a binary length.
- History-state Hamiltonians for quantum Turing machines with translationally invariant transition rules and a binary counter.
- Spectral gap bounds for one-dimensional propagation Hamiltonians restricted to well-formed states.

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## Sources

- D. Gottesman and S. Irani, “The Quantum and Classical Complexity of Translationally Invariant Tiling and Hamiltonian Problems”, *2009 50th Annual IEEE Symposium on Foundations of Computer Science* (2009), 95–104, [doi:10.1109/focs.2009.22](https://doi.org/10.1109/focs.2009.22) (Section 2: Definition 2.1 and Theorem 2.2 for TILING, Definition 2.3 of $\mathrm{QMA}_{\mathrm{EXP}}$, Definition 2.4 and Theorem 2.5 for 1-DIM TIH; Theorem 4.6 for one-dimensional tiling; periodic boundary conditions in Section 5.8; numbering of the full version [arXiv:0905.2419](https://arxiv.org/abs/0905.2419)).
