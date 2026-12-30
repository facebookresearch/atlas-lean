# Avoiding letters in a triangular table of a local rule is undecidable

A *triangular rule* consists of a finite set $\Lambda$ of letters, a *blank* $B \in \Lambda$, a *start letter* $a \in \Lambda$, a boundary symbol $\# \notin \Lambda$, a map $N \colon (\Lambda \cup \{\#\}) \times \Lambda \times \Lambda \to \Lambda$, and a set $E \subseteq \Lambda$ of *forbidden* letters.

Its *table* is the sequence of rows $x_1, x_2, x_3, \dots$ with $x_i = x_i[1] \cdots x_i[i] \in \Lambda^i$ that is determined by $x_1[1] = a$ and

$$
x_{i+1}[k] = N\bigl(x_i[k-1],\ x_i[k],\ x_i[k+1]\bigr) \qquad (i \ge 1,\ 1 \le k \le i + 1),
$$

where $x_i[0] = \#$ and $x_i[j] = B$ for $j > i$. The table *avoids* $E$ if no letter of $E$ occurs in any row.

There is no algorithm that decides, given a triangular rule, whether its table avoids the forbidden letters.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Radius one on the half-line](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/marked-cell-left-bounded-step.md)

## Expansion

A good expansion gives a page for the undecidability of halting on the blank tape for deterministic Turing machines with one tape that is infinite to the right, and then the table of such a machine, whose row $i$ is the content of the first $i$ cells after $i - 1$ steps.

## Sources

- ATLAS, [Three-cell update](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/local-step.md), for the local form of a Turing step. Triangular rules are defined here, and the undecidability is derived here.
