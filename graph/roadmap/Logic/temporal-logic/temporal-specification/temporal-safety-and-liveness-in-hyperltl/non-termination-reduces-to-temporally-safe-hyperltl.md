# Non-termination of Turing machines reduces to satisfiability of ∀∃ temporally safe HyperLTL

Non-termination of deterministic Turing machines reduces to satisfiability of temporal safety HyperLTL formulas with one universal and some existential trace quantifiers and a quantifier-free body with a single globally operator, next operators and a propositional condition at position zero.

**Lemma (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem for [temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md) is co-r.e.-hard already for formulas of the form $\forall\exists^*.\,G(X^*)$: a single universal and some existential trace quantifiers, and a body $G\phi \wedge \phi'$ with $\phi$ built from propositions, Booleans and $X$ and $\phi'$ propositional. Every co-recursively enumerable set many-one reduces to it.

## Depends on

- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Proof sketch

Reduce from an infinite run of a deterministic machine on a blank, left-bounded tape. Represent each cell on a trace by its symbol and a tag recording whether the head is there, with the control state if it is. An existential trace witnesses the initial configuration: blank tape and exactly one head, at cell zero. The one-head condition can be expressed there by requiring a head at position zero and imposing $G X\neg h$.

For each universally chosen trace, choose a successor trace and require the machine’s local update at every tape cell. At an interior cell, its new label is determined by the old labels of that cell and its two neighbours: the old head writes, changes state and moves, and cells elsewhere retain their symbols. A finite lookup table gives a Boolean constraint over three consecutive positions using $X$ and $XX$. At the boundary use the same local check with a fixed virtual left neighbour; the machine is chosen never to move left off the tape. This boundary check can be placed under the same $G$ by adding a left-end tag that holds at zero and nowhere after it on the initial trace, and is preserved between successor traces. An old head with a halting or undefined transition has no permitted successor. Each valid one-head configuration therefore has exactly the intended next valid configuration when a step is possible. Starting from the initial trace and iterating the existential witnesses yields an infinite machine run; conversely the configurations of an infinite run supply a model. The propositional initial conditions and the local checks combine into one outer $G$ and a propositional conjunct at zero.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1>: Lemma 3.10, its proof sketch, and Appendix A. The local update is described here as a finite table, including the left boundary.
