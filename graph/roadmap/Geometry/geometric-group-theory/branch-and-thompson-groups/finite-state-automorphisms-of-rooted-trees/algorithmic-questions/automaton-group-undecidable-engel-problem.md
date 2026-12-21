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

## Expansion

For a finite configuration $a=a_1\cdots a_m$, let $C(a)=C_{ea_1}\cdots C_{ea_m}$. In the encoding of Notation 3.6, the state-word map $Q$ sends the empty word to itself and satisfies $Q(ws)=Q(w)sQ(w)$ when $s$ is a single state. Thus $Q(C(a))$ is a palindrome. Taking the second palindrome to be the single state $C_{e,\#}$ gives a fixed $h=\sigma_{\nu C_{e,\#}}$, independent of $a$. For $g=\sigma_{Q(C(a))C_{e,\#}}$, the $n$-fold commutator with $h$ is $g^{(-2)^n}$. Hence $(g,h)$ is an Engel pair exactly when the order of $g$ divides some power of two.

The remaining steps are the effective conversion of each Turing-machine input into an initial configuration of the simulating cellular automaton, and the proof that the resulting $g$ has finite order exactly when the machine halts, with every such finite order a power of two. The latter uses the order bounds before and at halting in Sections 4–5 and the characterization in Corollary 5.5. The universal simulation in Section 6 then gives the effective reduction from the undecidable halting problem to the Engel problem in a single fixed automaton group.

## Sources

- P. Gillibert, "An automaton group with undecidable order and Engel problems", Journal of Algebra 497 (2018), 363–392, https://doi.org/10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2 (Theorem 1.2 and Theorem 6.1 of arXiv:1710.09733v2, with the commutator convention of Section 2).
