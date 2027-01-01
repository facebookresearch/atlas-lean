# The unbounding quantifier and the unbounded gaps predicate are effectively equivalent

Over $\omega$-words, monadic second-order logic with the unbounding quantifier defines the same languages as monadic second-order logic extended only by the gap predicate $\mathsf U_1$, with effective translations both ways.

Fix a finite nonempty alphabet and read each of its $\omega$-words as the order $(\mathbb N,<)$ together with one unary predicate per letter, holding at the positions that carry that letter. Let [MSO+U](monadic-second-order-logic-with-the-unbounding.md) be monadic second-order logic over these structures with the unbounding quantifier, and let MSO+$\mathsf U_1$ be full [monadic second-order logic](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md), whose set variables range over all sets of positions (all subsets of $\mathbb N$), over them extended, instead, by the [unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md) $\mathsf U_1(X)$. There is an algorithm that turns every MSO+U sentence into an MSO+$\mathsf U_1$ sentence over the same alphabet that holds in exactly the same $\omega$-words, and an algorithm doing the same in the opposite direction.

## Depends on

- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [The unbounding quantifier in full monadic second-order logic](monadic-second-order-logic-with-the-unbounding.md)
- [The unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The unbounding quantifier and the binary counting predicate are effectively equivalent](mso-u-and-u2-effective-equivalence.md): translations between MSO+U and MSO+$\mathsf U_2$.
- [The binary counting predicate and the unbounded gaps predicate are effectively equivalent](mso-u2-and-u1-effective-equivalence.md): translations between MSO+$\mathsf U_2$ and MSO+$\mathsf U_1$; composing them with the previous ones gives the translations in each direction.

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, *Undecidability of a weak version of MSO+U*, Logical Methods in Computer Science 16(1), 2020, paper 12, [doi:10.23638/LMCS-16(1:12)2020](https://doi.org/10.23638/LMCS-16(1:12)2020); read as [arXiv:1807.08506v5](https://arxiv.org/abs/1807.08506v5): Theorem 1.3, p. 12:2; the outline of its proof, p. 12:3; Lemma 2.2, p. 12:4, and Lemma 2.3, p. 12:5.
