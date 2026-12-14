# Halpern–Shoham interval temporal logic is undecidable

The interval temporal logic of Halpern and Shoham, with modalities for the begins, ends and meets relations between intervals and their inverses, is undecidable over every natural class of linear orders, and over the natural numbers its validity problem is not even arithmetical.

**Theorem (Halpern and Shoham, 1991).** For a linear order $(T, <)$, the worlds of $\mathrm{HS}$ are the intervals $[x, y]$ with $x, y \in T$ and $x \le y$, point intervals $[x, x]$ included. The modalities $\langle B \rangle$, $\langle E \rangle$ and $\langle A \rangle$ are interpreted by the relations: $[x, y]\, B\, [x, y']$ iff $x \le y' < y$ (begins); $[x, y]\, E\, [x', y]$ iff $x < x' \le y$ (ends); $[x, y]\, A\, [y, z]$ iff $y \le z$ (meets: the second interval starts where the first ends); together with the inverse modalities $\langle \bar B \rangle$, $\langle \bar E \rangle$, $\langle \bar A \rangle$. The remaining Allen relations, such as later (strictly after), during and overlaps, are definable, and point intervals are characterized by $[B]\bot$. The validity problem of $\mathrm{HS}$ (equivalently, its satisfiability problem) is undecidable over each of the following classes: all linear orders, all discrete linear orders, $(\mathbb N, <)$, $(\mathbb Z, <)$, all dense linear orders, $(\mathbb Q, <)$ and $(\mathbb R, <)$. Over $(\mathbb N, <)$ the validity problem is $\Pi^1_1$-hard, hence the satisfiability problem is $\Sigma^1_1$-hard; both bounds are optimal there, since satisfiability over $(\mathbb N, <)$ is a block of existential set quantifiers over the valuations followed by an arithmetical condition.

## Expansion

Undecidability encodes Turing machine computations (equivalently, tilings of the quadrant) into interval structures: intervals of unit length represent tape cells, and the begins, ends and meets relations relate configurations at consecutive times, so that a formula is satisfiable exactly when the machine has an infinite (or recurring) run. Over $(\mathbb N, <)$ the encoding can force a computation that visits a given state infinitely often, a $\Sigma^1_1$-complete property, which gives $\Sigma^1_1$-hardness of satisfiability and $\Pi^1_1$-hardness of validity. Over classes of linear orders defined by first-order axioms, validity reduces to first-order validity over pairs of points and is recursively enumerable, so for those classes undecidability is the sharp statement. For dense orders the encoding uses propositions to mark a discrete skeleton of intervals.

Key unstated prerequisites needed before this node is ready for formalization:

- Interval semantics with point intervals and the Allen relations definable from begins, ends and meets
- Encodings of Turing machine runs or tilings into interval structures
- The analytical hierarchy and the $\Sigma^1_1$-completeness of recurring computations

## Depends on

- [Horn fragments of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md)

## Proof depends on

- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- J. Y. Halpern and Y. Shoham, "A propositional modal logic of time intervals", Journal of the ACM 38(4) (1991), 935–962, [doi:10.1145/115234.115351](https://doi.org/10.1145/115234.115351) (undecidability results of Section 3).
