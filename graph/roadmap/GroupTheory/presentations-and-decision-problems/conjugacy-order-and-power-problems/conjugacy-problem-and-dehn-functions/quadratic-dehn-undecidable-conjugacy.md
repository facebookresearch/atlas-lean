# A finitely presented group with quadratic Dehn function and undecidable conjugacy problem

There exists a finitely presented group whose Dehn function is quadratic and whose conjugacy problem is undecidable. This solves a problem of Rips from 1994.

For a finite presentation $\langle A \mid R \rangle$, the Dehn function $f(n)$ is the least non-decreasing function such that every word of length at most $n$ representing $1$ is freely equal to a product of at most $f(n)$ conjugates of relators and their inverses; it is quadratic when it is bounded above and below by quadratic functions up to the usual equivalence ($f \preceq g$ if $f(n) \le C g(Cn) + Cn$ for some $C$). There exists a finitely presented group with quadratic Dehn function and undecidable conjugacy problem (Theorem 1.2 of the source).

A finitely presented group with quadratic Dehn function has decidable word problem, so the group of the theorem separates the word and conjugacy problems.

## Depends on

- [Group](../../../group-basics/group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Van Kampen diagram over a finite presentation](van-kampen-diagram.md)
- [Minimum van Kampen filling area of a word](minimum-van-kampen-filling-area.md)
- [Hub cell in a van Kampen diagram](hub-cell.md)

## Expansion

The construction adapts earlier small-Dehn-function methods. It starts with a unary-input Turing machine whose accepted language is nonrecursive. The remaining machine steps are to specify the S-machine and its simulation, prove the correspondence between accepted inputs and accepting computations, and account for the augmentation that lets configurations in long computations be reached in linear time and space. The group construction must give the augmented machine's presentation, show that it is a multiple HNN extension of a free group, and specify the quotient by the hub relators. The actual presentation lists two hub relators, one of which follows from the other together with the remaining relations. The conjugacy reduction must show that the word encoding an input is conjugate to the fixed accept word exactly when the input is accepted; this uses computation trapezia and the exclusion of disks from the relevant minimal annular diagrams.

For the area argument, one must relate the minimum diagram area of each null word to its least number of conjugated relators. The quadratic upper bound requires the construction and area estimates for disks built around hubs, the control of diagram pieces without hubs, and the replacement of large trapezia by smaller fillings to produce a quadratic-area diagram for every null word. The minimum filling area is the quantity bounded; the comparison with larger fillings of the same boundary word is a separate part of the diagram argument. A matching quadratic lower bound is also needed.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Conjugacy problem in groups with quadratic Dehn function", Bulletin of Mathematical Sciences 10 (2020), no. 1, article 1950023, https://doi.org/10.1142/S1664360719500231; read in arXiv:1809.00280v3 (Theorem 1.2 of arXiv:1809.00280v3).
