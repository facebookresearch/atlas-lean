# Terhal–DiVincenzo: hardness of sampling constant-depth quantum circuits

Terhal and DiVincenzo showed that an efficient classical simulation, with multiplicative accuracy below 1/3, of the output distributions of a specific family of quantum circuits of depth at most four would place BQP inside the class AM, early evidence that shallow quantum circuits are hard to simulate.

**Theorem (Terhal–DiVincenzo, 2004).** (a) *Depth reduction.* Every polynomial-size circuit of one-qubit gates and CNOT gates can be converted, by Gottesman–Chuang gate teleportation, into an adaptive circuit $G$ in which all multi-qubit operations are preparations of the four-qubit state $|\Psi_C\rangle$ and Bell measurements, and later one-qubit gates depend on earlier measurement outcomes. For each guess string $g$ of the measurement outcomes, the nonadaptive circuit $G(g)$ obtained by replacing every outcome by its guess starts from $|0 \cdots 0\rangle$, uses only one- and two-qubit gates, and has depth at most four, counting the final layer of computational-basis measurements as one of the four time steps.

(b) *Hardness.* Call a uniformly generated family of quantum circuits *efficiently simulable with accuracy $\epsilon$* if there are uniformly generated classical Boolean circuits whose depth and number $r$ of uniformly random input bits are polynomial in the width and depth of the quantum circuit, such that for every output string $b$ the number $N(b)$ of random inputs producing $b$ satisfies $|N(b)/2^r - p(b)| \le \epsilon\, p(b)$, where $p(b)$ is the probability of measuring $b$. If the family $\{G(g = 0)\}$ of part (a) is efficiently simulable with some accuracy $\epsilon < 1/3$, then $\mathrm{BQP} \subseteq \mathrm{AM}$.

Exact classical sampling in this sense is the special case $\epsilon = 0$.

## Expansion

For (a), in the nonadaptive circuit all Bell measurements can be moved to the end; the circuit then consists of one layer preparing Bell pairs and acting on data qubits, one layer of two-qubit gates completing the states $|\Psi_C\rangle$ (which implement CNOT by teleportation), one layer of one-qubit rotations from the Bell basis to the computational basis, and the final measurement layer. When all outcomes equal the guess $g = 0$, no corrections are needed and the output equals that of the original circuit. For (b), given $L \in \mathrm{BQP}$ decided by such a circuit, all $2^k$ outcome strings $y$ of the $k$ teleportation measurements are equally likely, so the probability that $G(0)$ outputs $y = 0$ together with acceptance is the acceptance probability times $2^{-k}$; with an $\epsilon$-accurate simulator using $r$ random bits, the set of random strings producing $y = 0$ and acceptance has size at least $(1-\epsilon)(2/3)2^{r-k}$ for yes instances and at most $(1+\epsilon)(1/3)2^{r-k}$ for no instances, and these bounds are separated exactly when $\epsilon < 1/3$; Arthur and Merlin distinguish the two set sizes by the Goldwasser–Sipser set lower-bound protocol. The paper separately shows that an efficient *density computation* (all conditional marginals on constant-size output blocks) for depth-four circuits would give $\mathrm{PH} = \mathrm{BPP} = \mathrm{BQP}$ (Corollary 2), while every depth-three circuit admits an efficient density computation (Proposition 2); those statements are not part of this node.

Key unstated prerequisites needed before this node is ready for formalization:

- Gate teleportation of CNOT through the four-qubit state $|\Psi_C\rangle$ with Pauli byproducts, and deferral of measurements in nonadaptive circuits.
- The depth-counting convention (time steps of one- and two-qubit gates, including the final measurement layer).
- Arthur–Merlin games and the Goldwasser–Sipser set lower-bound protocol for approximate set sizes.
- The multiplicative-accuracy simulation notion and its relation to counting accepted random strings.

## Depends on

- [BQP is contained in PP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pp.md)
- [Gate teleportation](../../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)

## Proof depends on

- [Gate teleportation](../../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)

## Sources

- B. M. Terhal and D. P. DiVincenzo, “Adaptive Quantum Computation, Constant Depth Quantum Circuits and Arthur-Merlin Games”, *Quantum Information and Computation* 4(2) (2004), 134–145, [doi:10.26421/qic4.2-5](https://doi.org/10.26421/qic4.2-5) (Definitions 9 and 11, Lemma 1 for depth at most four, Section 4 Theorem 3 for $\mathrm{BQP} \subseteq \mathrm{AM}$; Corollary 2 and Proposition 2 for the separate density-computation results).
