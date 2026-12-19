# A three-register machine with recursively inseparable output sets

A *three-register machine with additional input and output registers* $M$ consists of a natural number $m \ge 2$ of states $\{0, \dots, m - 1\}$, five natural-number registers ($\mathrm{Input}$, $\mathrm{Output}$, $\mathrm{Reg0}$, $\mathrm{Reg1}$, $\mathrm{Reg2}$), and an instruction for each state $i \in \{0, \dots, m - 1\}$ of one of the three forms

$$
i : \mathrm{Reg} := \mathrm{Reg} + 1;\ \mathrm{goto}\ j, \qquad
i : \mathrm{Reg} := \max(\mathrm{Reg} - 1, 0);\ \mathrm{goto}\ j, \qquad
i : \mathrm{If}\ \mathrm{Reg} = 0\ \mathrm{then}\ \mathrm{goto}\ j\ \mathrm{else}\ \mathrm{goto}\ k,
$$

where $0 \le j, k < m$ and $\mathrm{Reg}$ is one of the five registers. A *configuration* of $M$ is a $6$-tuple $(\mathrm{state}, \mathrm{input}, \mathrm{output}, \mathrm{reg0}, \mathrm{reg1}, \mathrm{reg2}) \in \mathbb{N}^6$ with $\mathrm{state} < m$. On input $k \in \mathbb{N}$, the computation starts in the initial configuration $(0, k, 0, 0, 0, 0)$ and advances deterministically by executing the instruction of the current state until it reaches the halting state $1$, at which point the computation terminates and outputs the value of $\mathrm{Output}$; write $M(k) = r$ if the computation on input $k$ reaches state $1$ with $\mathrm{Output} = r$.

**Theorem.** There exists a three-register machine $M$ with additional input and output registers such that the disjoint sets $\{k \in \mathbb{N} : M(k) = 0\}$ and $\{k \in \mathbb{N} : M(k) = 1\}$ are [recursively inseparable](../../recursively-inseparable.md).

## Depends on

- [Recursively Inseparable](../../recursively-inseparable.md)

## Proof depends on

None.

## Expansion

Nies introduces this machine model in the proof of Theorem 2.1 (pp. 11–12) and fixes a machine $M$ with recursively inseparable $0$-output and $1$-output sets without proof (p. 13). A good expansion links pages proving the existence of two disjoint recursively enumerable sets of natural numbers that are recursively inseparable, and showing that any partial computable function (in particular one taking value $0$ on the first set, value $1$ on the second, and diverging elsewhere) is computed by a three-register machine with input and output registers. Leads include [Simulation of single-tape Turing machines by three-counter and four-counter machines](../../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-four-counter-tm-simulation.md) and [Every partial recursive function is URM-computable](../../../../../TheoryOfComputation/equivalence-of-models/partrec-to-urm.md).

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 2, proof of Theorem 2.1, pp. 11–13.
