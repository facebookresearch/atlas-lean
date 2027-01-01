# MSO instructions do not add power to deterministic two-way transducers

Over finite alphabets, a [deterministic two-way finite-state transducer](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/two-way-transducers-and-mso-transductions.md) computes the same class of string transductions with or without either of the following extensions:

- **Regular look-around:** a transition can test the letter at the head and membership of the strict prefix and strict suffix on either side in specified regular languages.
- **MSO instructions:** a test is an MSO formula with one free position variable, evaluated at the head. A move is given by a formula with two free positions, the old and new head positions. On every input with its endmarkers, for each old position there is at most one new position satisfying the formula. Thus a move may jump, but it is not a nondeterministic choice.

The equality is between the realized input–output relations, including their domains. It is separate from the equivalence with MSO-definable string transductions. It applies to any finite input alphabet, in particular one in which a letter carries additional bits marking fixed input positions. Lemma 8 replaces MSO tests and jumps by regular look-around and single steps. Lemma 6 removes look-around by using a series of deterministic two-way transductions to annotate the input with the test outcomes and then simulate the machine.

## Depends on

- [Two-way transducers and MSO-definable string transductions](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/two-way-transducers-and-mso-transductions.md)
- [Monadic second-order logic over words](../../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

- [Büchi–Elgot–Trakhtenbrot theorem](../../../omega-automata-and-games/monadic-logic-on-infinite-words/mso-definable-languages-are-regular.md)

## Expansion

The look-around elimination needs closure of deterministic two-way transductions under composition (Proposition 4, credited to Chytil and Jákl), also used by the [main MSO-transduction equivalence](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/mso-transductions-are-two-way-transductions.md). The reduction from MSO instructions needs the decomposition of a regular language with a unique marked letter into finitely many disjoint prefix–letter–suffix products (Lemma 7, applied twice for two markers).

## Sources

- J. Engelfriet and H. J. Hoogeboom, “MSO definable string transductions and two-way finite-state transducers”, *ACM Transactions on Computational Logic* 2(2), 2001, 216–254, [doi:10.1145/371316.371512](https://doi.org/10.1145/371316.371512); the locators refer to the technical report Leiden TR 98-13, [arXiv:cs/9906007v1](https://arxiv.org/abs/cs/9906007v1), Section 2, the definitions of the extended machines, Proposition 4, Lemmas 5–8 and Theorem 9.
