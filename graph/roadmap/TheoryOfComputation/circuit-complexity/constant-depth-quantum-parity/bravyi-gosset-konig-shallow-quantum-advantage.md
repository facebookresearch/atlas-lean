# Bravyi–Gosset–König theorem: unconditional separation between constant-depth quantum and classical circuits

Constant-depth quantum circuits with two-qubit gates unconditionally outperform constant-depth classical circuits with bounded fan-in, providing an oracle-free separation between quantum and classical shallow circuits.

**Theorem (Bravyi, Gosset, and König, 2018).** There exists an explicit family of search problems (the *2D Hidden Linear Function* problem $\mathrm{HLF}_N$ on $N$-bit inputs arranged on a 2D square grid) such that:

1. (**Quantum upper bound**) $\mathrm{HLF}_N$ is solved with probability $1$ by a constant-depth quantum circuit ($\mathsf{QNC}^0$) of 2D geometrically local Clifford gates and single-qubit measurements.
2. (**Classical lower bound**) Every randomized (or deterministic) classical Boolean circuit with gates of fan-in at most $K$ that solves $\mathrm{HLF}_N$ with success probability exceeding $7/8$ must have depth at least $\Omega\!\left(\frac{\log N}{\log K}\right)$.

In particular, $\mathrm{HLF}_N \in \mathsf{FQNC}^0 \setminus \mathsf{FNC}^0$, unconditionally separating constant-depth quantum circuits from constant-depth classical bounded-fan-in circuits.

## Depends on

- [Worst-input parity lower bound for constant-depth quantum circuits](general-advantage-parity-lower-bound.md)

## Proof depends on

- [Worst-input parity lower bound for constant-depth quantum circuits](general-advantage-parity-lower-bound.md)

## Expansion

Formalize the 2D Hidden Linear Function search problem (equivalently, the nonlocal Magic Square / GHZ parity game embedded into a 2D cluster state on an $L \times L$ grid). Prove: (1) preparing a 2D cluster state in constant depth and applying single-qubit $S$/$H$/Pauli measurements controlled by the input bits yields a valid linear function solution with probability $1$ via stabilizer identities; (2) for any classical circuit of depth $d$ and fan-in $K$, every output bit depends on a lightcone of at most $K^d$ input bits; if $K^d = o(\sqrt{N})$, use a probabilistic/combinatorial packing argument to locate three well-separated vertices on the grid whose classical lightcones are pairwise disjoint, embedding an instance of the 3-party GHZ / Mermin–Peres nonlocal game whose classical winning probability is strictly bounded away from $1$ ($\le 3/4$), forcing depth $\Omega(\log N / \log K)$.

## Sources

- S. Bravyi, D. Gosset, and R. König, "Quantum advantage with shallow circuits", *Science* 362(6412) (2018), 308–311.
