# Pnueli–Rosner undecidability of distributed synthesis

Synthesis of distributed reactive systems from temporal specifications is undecidable already for two processes with private inputs, while for pipeline architectures it is decidable with non-elementary complexity.

**Theorem (Pnueli and Rosner, 1990).** An architecture is a directed graph of processes and the environment, each edge labelled by a set of Boolean variables, where each process observes only its incoming variables. For the architecture $\mathcal A_0$ with two processes $p_1, p_2$ that receive private inputs $x_1, x_2$ from the environment and produce outputs $y_1, y_2$, with no communication between them, it is undecidable whether an LTL specification over $\{x_1, x_2, y_1, y_2\}$ is realizable by a pair of strategies $f_1 : (2^{\{x_1\}})^+ \to 2^{\{y_1\}}$, $f_2 : (2^{\{x_2\}})^+ \to 2^{\{y_2\}}$. For pipeline architectures, in which the processes form a chain $p_1 \to p_2 \to \cdots \to p_n$ and only $p_1$ reads the environment, realizability is decidable, with a non-elementary lower bound in $n$.

## Expansion

Undecidability reduces the halting problem for Turing machines: the environment challenges each process with a configuration index, and the specification forces each process to output successive configurations consistently, so the two independent processes can win only by jointly encoding a halting computation. For pipelines, the specification is turned into a tree automaton, which is then processed along the chain. For each process the alphabet of observations is changed to the variables that this process can see, which yields an alternating tree automaton, and then alternation is eliminated, that is, the automaton is replaced by an equivalent nondeterministic one. (No work is needed in the other direction, since a nondeterministic automaton is a special alternating one.) Each elimination of alternation costs an exponential, so the bound is a tower of exponentials whose height grows with the length of the chain.

Key unstated prerequisites needed before this node is ready for formalization:

- Architectures and the semantics of distributed strategies with partial observation
- Reduction from Turing-machine computations to coordination games with incomplete information

## Depends on

None.

## Proof depends on

- [The halting problem is undecidable by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- A. Pnueli and R. Rosner, "Distributed reactive systems are hard to synthesize", in *Proceedings of the 31st Annual IEEE Symposium on Foundations of Computer Science* (1990), 746–757, [doi:10.1109/FSCS.1990.89597](https://doi.org/10.1109/FSCS.1990.89597) (main theorems).
