# Recurring computations of two-counter machines with saturating decrements are Σ¹₁-hard

Consider nondeterministic two-counter machines with counters $c_1, c_2$ over $\mathbb N$ and instructions $l_1, \ldots, l_n$. Each instruction has one of these forms, for $x \in \{1, 2\}$:

- increment $c_x$, then move to one of two given instructions, chosen nondeterministically;
- decrement $c_x$, leaving it at $0$ if it is already $0$, then move to one of two given instructions, chosen nondeterministically;
- if $c_x = 0$ move to one given instruction, otherwise to another, leaving both counters unchanged;
- halt, with no successor.

A configuration is a triple $(l_i, v_1, v_2)$ of an instruction and the values of the two counters. A computation is a sequence of configurations that starts at $(l_1, 0, 0)$, each obtained from the previous one by executing its instruction, and it is *recurring* if it is infinite and visits $l_1$ infinitely often.

**Theorem.** The question whether a given machine admits a recurring computation is [$\Sigma^1_1$-hard](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): every $\Sigma^1_1$ set many-one reduces, by a computable function, to the set of codes of machines that have a recurring computation. Machines are coded as natural numbers by a fixed computable coding.

## Expansion

A good expansion adds a page reducing, by a computable map, the recurring-computation problem for the machines of [the existing hardness result](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md), whose decrements are enabled only on positive counters, to the problem for the machines above.

## Depends on

- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md): the same problem for machines whose decrements are enabled only on positive counters.
- [Many-one reducibility is transitive](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)
- The translation between the two machine models, a distinct prerequisite with no page here; see `## Expansion`.

## Sources

The $\Sigma^1_1$-hardness for these machines is derived here. The following credits are for the conventions of this page only:

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): Section 2.5, p. 4, the machine model, its computations and the recurring condition.
