# Bravyi: quantum 2-SAT is in polynomial time

Bravyi gave a classical algorithm deciding whether a family of two-qubit projectors has a common zero vector, the quantum analogue of 2-SAT, using $O(n^4)$ exact arithmetic operations on $n$ qubits; it generalizes unit propagation for classical 2-SAT.

**Theorem (Bravyi, 2006/2011).** Fix a field $\mathbb{F} \subset \mathbb{C}$ in which addition, multiplication, division and equality testing are carried out exactly (for example $\mathbb{Q}(i)$, or a fixed number field presented by its rational coordinates, as in Bravyi's remark on exact representations). Quantum $2$-SAT over $\mathbb{F}$ is the problem: given an integer $n \ge 2$ and, for every pair $1 \le a < b \le n$, a projector $\Pi_{a,b}$ on the two qubits $a, b$ (tensored with the identity elsewhere, possibly $\Pi_{a,b} = 0$) given by its $4 \times 4$ matrix with entries in $\mathbb{F}$, decide whether there is a nonzero $|\Psi\rangle \in (\mathbb{C}^2)^{\otimes n}$ with $\Pi_{a,b}|\Psi\rangle = 0$ for all $a < b$. (Several constraints on the same pair are equivalent to the single projector onto the span of their ranges.) The input consists of $O(n^2)$ field elements. There is a deterministic classical algorithm that decides quantum $2$-SAT using $O(n^4)$ arithmetic operations and equality tests in $\mathbb{F}$ (unit cost per field operation); on yes-instances it also outputs a satisfying state described by one-qubit states and the sequence of two-qubit reductions performed. The operation count is a statement in this exact arithmetic model, not a bound on bit complexity.

## Expansion

The algorithm reduces an $n$-qubit instance to an equivalent instance on fewer qubits using $O(n^3)$ operations, and is applied $O(n)$ times. If some $\Pi_{a,b}$ has rank $4$ the instance is unsatisfiable. If it has rank $3$, every satisfying state has the form $|\phi\rangle_{ab} \otimes |\Psi'\rangle$ with $|\phi\rangle$ spanning the kernel of $\Pi_{a,b}$, and the remaining constraints become one- and two-qubit constraints on $n - 2$ qubits. If it has rank $2$, qubits $a$ and $b$ merge into one logical qubit supported on the kernel of $\Pi_{a,b}$. When all ranks are at most one, Bravyi's Lemma 1 generates new rank-one constraints from pairs of constraints sharing a qubit, analogous to resolution in classical 2-SAT; either a constraint of rank at least $2$ appears, or the constraint set becomes complete, and a complete set of rank-one constraints is always satisfied by a product of one-qubit states. Working with spanning vectors of kernels and forbidden subspaces rather than normalized vectors, every step is a computation of ranks, kernels and products of matrices over $\mathbb{F}$, which is what the operation count charges. Bravyi's paper also proves $\mathrm{QMA}_1$-completeness of quantum $k$-SAT for $k \ge 4$; that hardness statement, as a consequence of the stronger quantum $3$-SAT result, is treated on the Gosset–Nagaj page, which builds on this one.

Key unstated prerequisites needed before this node is ready for formalization:

- Frustration-free local Hamiltonians and their zero-energy ground spaces, written as common kernels of projectors.
- The rank-$3$ elimination and rank-$2$ merging reductions, and Bravyi's Lemma 1 for generating constraints from rank-one projectors sharing a qubit.
- The characterization of complete sets of rank-one two-qubit constraints and their product-state solutions.
- An exact arithmetic model over a fixed field, with unit-cost field operations and equality tests.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Sources

- S. Bravyi, “Efficient algorithm for a quantum analogue of 2-SAT”, *Contemporary Mathematics* 536 (2011), 33–48, [doi:10.1090/conm/536/10552](https://doi.org/10.1090/conm/536/10552) (Section II, the quantum 2-SAT algorithm with Lemma 1 and the $O(n^4)$ count; definition and exact-representation remark in Section I; arXiv version [quant-ph/0602108](https://arxiv.org/abs/quant-ph/0602108)).
