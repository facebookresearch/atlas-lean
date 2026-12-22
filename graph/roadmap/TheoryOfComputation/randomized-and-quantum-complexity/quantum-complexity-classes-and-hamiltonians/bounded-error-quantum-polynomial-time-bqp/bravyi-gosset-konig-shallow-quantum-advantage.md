# Bravyi–Gosset–König theorem: unconditional separation between constant-depth quantum and classical circuits

Constant-depth quantum circuits with two-qubit gates unconditionally outperform constant-depth classical circuits with bounded fan-in on an explicit relational search problem.

**Theorem (Bravyi, Gosset, and König, 2018).** Define the *2D Hidden Linear Function* relational search problem $\mathrm{2D\text{-}HLF}_n$ on an $n$-site two-dimensional square grid: an input is a pair $(A, b)$ where $A \in \{0, 1\}^{n \times n}$ is the symmetric adjacency matrix of a subgraph of the 2D grid and $b \in \{0, 1\}^n$, specifying the quadratic form $q : \mathbb{F}_2^n \to \mathbb{Z}_4$ given by

$$
q(x) = 2 \sum_{1 \le \alpha < \beta \le n} A_{\alpha, \beta} x_\alpha x_\beta + \sum_{\alpha=1}^n b_\alpha x_\alpha \pmod{4}
$$

and the linear subspace $\mathcal{L}_q = \{x \in \mathbb{F}_2^n : q(x \oplus y) = q(x) + q(y) \pmod{4} \;\forall y \in \mathbb{F}_2^n\}$; a valid output is any vector $z \in \mathbb{F}_2^n$ satisfying $q(x) = 2 \sum_{\alpha=1}^n z_\alpha x_\alpha \pmod{4}$ for all $x \in \mathcal{L}_q$. Then:

1. (**Quantum upper bound**) $\mathrm{2D\text{-}HLF}_n$ is solved with probability $1$ by a constant-depth quantum circuit ($\mathsf{QNC}^0$) of 1- and 2-qubit Clifford gates acting locally on the 2D grid, followed by single-qubit computational-basis measurements.
2. (**Classical lower bound**) Every randomized (or deterministic) classical Boolean circuit with gates of fan-in at most $K$ (even with unbounded fan-out and long-range gates) that solves $\mathrm{2D\text{-}HLF}_n$ with success probability exceeding $7/8$ on every input must have depth $\Omega\!\left(\frac{\log n}{\log K}\right)$.

In particular, for relational search classes, $\mathrm{2D\text{-}HLF}_n \in \mathsf{FQNC}^0 \setminus \mathsf{FNC}^0$.

## Depends on

- [Depth of a flat Boolean circuit](../../../complexity-classes/time-and-space-complexity-classes/circuit-depth.md)
- [The class NC^k](../../../complexity-classes/time-and-space-complexity-classes/nck.md)
- [The Clifford group on $n$ qubits](clifford-group-on-n-qubits.md)

## Proof depends on

- [Stabilizer groups and stabilizer states](stabilizer-groups-and-stabilizer-states.md)

## Expansion

Add a planned definition page for $\mathrm{2D\text{-}HLF}_n$ and relation classes $\mathsf{FQNC}^0, \mathsf{FNC}^0$. Prove: (1) preparing a 2D graph/cluster state in constant depth ([stabilizer states](stabilizer-groups-and-stabilizer-states.md) and [the Clifford group](clifford-group-on-n-qubits.md)) and applying $U_q |x\rangle = i^{q(x)} |x\rangle$ via constant-depth local $CZ$ and $S$ gates followed by Hadamard and $Z$-basis measurements outputs a valid solution $z$ with certainty (Fourier weight on $z$ is nonzero iff $z$ solves $\mathrm{2D\text{-}HLF}_n$); (2) for any classical circuit of depth $d$ and fan-in $K$, every output bit depends on a lightcone of at most $K^d$ input bits; if $K^d$ is sufficiently small ($d = o(\log n / \log K)$), use a combinatorial packing argument on the 2D grid to embed a generalized GHZ (cycle) nonlocal game on a 2D graph state across separated lightcones whose classical winning probability is at most $3/4$ (and hence overall circuit success probability is at most $7/8$, Bravyi, Gosset, and König, 2018, Section 4).

## Sources

- S. Bravyi, D. Gosset, and R. König, "Quantum advantage with shallow circuits", *Science* 362(6412) (2018), 308–311 (full version: arXiv:1704.00690, Sections 3–4).
