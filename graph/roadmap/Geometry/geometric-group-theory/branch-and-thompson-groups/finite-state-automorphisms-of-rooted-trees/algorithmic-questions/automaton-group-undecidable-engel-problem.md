# Some automaton group has undecidable Engel problem

There is an automaton group in which no algorithm decides, for elements $g$ and $h$, whether some iterated commutator $[\dots[[g, h], h], \dots, h]$ is trivial. This answers a question of Bartholdi.

With the commutator $[g, h] = g^{-1}h^{-1}gh$, a pair $(g, h)$ of elements of a group is an Engel pair if there is $n \ge 1$ such that the $n$-fold iterated commutator $[\dots[[g, h], h], \dots, h]$, with $h$ appearing $n$ times, is the identity. The Engel problem for a group with a finite generating set asks for an algorithm that decides, given two words $v, w$, whether the pair of elements they represent is an Engel pair.

There exists an automaton group $G$ whose Engel problem is undecidable; the same group also has undecidable order problem (Theorem 1.2 and Theorem 6.1 of the source).

## Depends on

- [Automaton group](../automaton-actions/automaton-group.md)
- [Order problem and torsion problem of a finitely generated group](../../../../../GroupTheory/presentations-and-decision-problems/conjugacy-order-and-power-problems/order-and-power-problems/order-problem.md)
- [Group](../../../../../GroupTheory/group-basics/group.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Iterated commutators for Engel lengths](../../../../../GroupTheory/commutators-and-engel-conditions/engel-elements/engel-comm.md)

## Proof depends on

- [Some automaton group has undecidable order problem](automaton-group-undecidable-order-problem.md)
- [Iterated commutators of simulation palindromes are signed powers](gillibert-palindrome-engel-powers.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- [When the order of a monoid element is a power of a prime](../../../../../GroupTheory/orders-and-spectra/element-orders/exists-order-of-eq-prime-pow-iff.md)
- [Finite configuration of a cellular automaton](cellular-automaton-finite-configuration.md)
- [Halting from a finite cellular automaton configuration](cellular-automaton-halting.md)
- [The halting problem for single-tape machines is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

- Effective encoding of machine inputs by finite configurations and simulation words with a fixed second element.
- Equivalence of halting and finite order for the encoded elements, with power-of-two orders in the finite case.
- The uniform halting reduction for a single automaton group.

## Sources

- P. Gillibert, "An automaton group with undecidable order and Engel problems", Journal of Algebra 497 (2018), 363–392, https://doi.org/10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2 (Theorem 1.2 and Theorem 6.1 of arXiv:1710.09733v2, with the commutator convention of Section 2).
