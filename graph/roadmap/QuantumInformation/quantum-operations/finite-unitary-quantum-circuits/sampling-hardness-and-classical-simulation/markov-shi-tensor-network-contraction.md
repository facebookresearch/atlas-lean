# Markov–Shi: simulating quantum circuits by contracting tensor networks

Markov and Shi showed that the output probabilities of a quantum circuit whose circuit graph has treewidth d can be computed deterministically with a number of arithmetic operations polynomial in the circuit size and exponential only in d, so circuits of logarithmic treewidth are classically simulable.

**Theorem (Markov–Shi, 2008).** Let $C$ be a quantum circuit on $n$ input qubits with $T$ gates, each a quantum operation (superoperator) acting on at most a fixed constant number $c$ of qubits, applied to a computational basis input $|x\rangle$, $x \in \{0,1\}^n$; at the end every output qubit is either measured in the computational basis or traced out. Let $G_C$ be the circuit graph: one vertex per gate, one extra vertex at the open end of every input wire and of every output wire (so idle qubits contribute an input–output edge), and one edge per wire segment. Write $|C| = n + T$ and $d = \mathrm{tw}(G_C)$.

(a) *Arithmetic model.* There is a deterministic algorithm that, given $C$ (each gate as its table of complex matrix entries), $x$, and an outcome $y$ on the measured output qubits, computes the probability of observing $y$ exactly using $|C|^{O(1)} \exp(O(d))$ arithmetic operations $+, -, \times$ on complex numbers, where the constants in $O(\cdot)$ depend only on $c$.

(b) *Bit model.* If every gate entry is a Gaussian rational $a + bi$ with $a, b \in \mathbb{Q}$ written in binary, with total bit length $L$, the same probability is a rational number that a deterministic Turing machine computes exactly in time $\mathrm{poly}(|C|, L) \exp(O(d))$.

(c) In particular, if $d = O(\log |C|)$ then these probabilities are computable in time polynomial in $|C|$ (and in $L$ under (b)); for a circuit of depth $D$ whose gates act only on qubits at distance at most $q$ in a fixed linear order, the cost is $|C|^{O(1)} \exp(O(qD))$.

The theorem concerns evaluation of output probabilities (deterministic simulation in the source's sense), not sampling.

## Expansion

Each input state, gate, measurement projector and trace-out operator is represented by a tensor with one index of dimension four per incident wire (operators in the Pauli-type basis $\{|b_1\rangle\langle b_2|\}$), so that the requested probability is the full contraction of a tensor network whose underlying graph is $G_C$. Markov and Shi define the contraction complexity of a network as the minimum, over contraction orders, of the largest rank of an intermediate tensor, show that it equals the treewidth of the line graph of $G_C$, and bound this by $O(\Delta(G_C) \cdot \mathrm{tw}(G_C))$ with $\Delta(G_C) \le 2c$; contracting along an order obtained from an approximately optimal tree decomposition then costs $|C|^{O(1)} 4^{O(d)}$ arithmetic operations. For (b), every intermediate entry is a sum of products of one entry from each contracted tensor, over at most $4^{O(|C|)}$ index assignments, so a common denominator dividing the product of all entry denominators and a numerator of at most $L + O(|C|)$ bits keep every intermediate number of polynomial bit length. Part (c) is the corollary that bounded-range circuits of depth $D$ have treewidth $O(qD)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Tensors, tensor networks and the arithmetic cost of contracting along a given elimination order.
- Treewidth, tree decompositions, elimination orderings and the relation between the treewidth of a graph and of its line graph.
- The representation of quantum operations, inputs, projective measurements and partial traces as tensors whose contraction gives an outcome probability.
- Bit-length bounds for sums of products of Gaussian rationals, for the bit-model clause.

## Depends on

- [Projected entangled pair states](../../../quantum-states-distances-and-entropy/tensor-network-states/projected-entangled-pair-states.md)

## Proof depends on

- [Projected entangled pair states](../../../quantum-states-distances-and-entropy/tensor-network-states/projected-entangled-pair-states.md)

## Sources

- I. L. Markov and Y. Shi, “Simulating Quantum Computation by Contracting Tensor Networks”, *SIAM Journal on Computing* 38(3) (2008), 963–981, [doi:10.1137/050644756](https://doi.org/10.1137/050644756) (Theorem 1.1, restated rigorously as Theorem 4.6; Corollaries 1.2 and 1.5; circuit model and circuit graph in Section 2).
