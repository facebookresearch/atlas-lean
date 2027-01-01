# The binary counting predicate and the unbounded gaps predicate are effectively equivalent

Over $\omega$-words, monadic second-order logic extended by the two-argument counting predicate $\mathsf U_2$ and monadic second-order logic extended by the one-argument gap predicate $\mathsf U_1$ define the same languages, with effective translations both ways.

Fix a finite nonempty alphabet and read each of its $\omega$-words as the order $(\mathbb N,<)$ together with one unary predicate per letter, holding at the positions that carry that letter. Let MSO+$\mathsf U_2$ and MSO+$\mathsf U_1$ be full [monadic second-order logic](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md), whose set variables range over all sets of positions (all subsets of $\mathbb N$), over these structures extended by the [unbounded interval counting predicate](unbounded-interval-counting-predicate.md) $\mathsf U_2(R,I)$ and by the [unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md) $\mathsf U_1(X)$, respectively. There is an algorithm that turns every MSO+$\mathsf U_2$ sentence into an MSO+$\mathsf U_1$ sentence over the same alphabet that holds in exactly the same $\omega$-words, and an algorithm doing the same in the opposite direction.

## Depends on

- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [The unbounded interval counting predicate](unbounded-interval-counting-predicate.md)
- [The unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Unbounded dimension of an encoded vector sequence is definable in MSO+U1](unbounded-dimension-is-definable-in-mso-u1.md): used to define the binary counting predicate from the unbounded gaps predicate.

## Remarks

The source's claims beyond the statement above. One direction is immediate, since $\mathsf U_1(X)$ holds exactly when $\mathsf U_2(X,\mathbb N\setminus X)$ does (remark after Lemma 2.3, p. 12:5).

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, *Undecidability of a weak version of MSO+U*, Logical Methods in Computer Science 16(1), 2020, paper 12, [doi:10.23638/LMCS-16(1:12)2020](https://doi.org/10.23638/LMCS-16(1:12)2020); read as [arXiv:1807.08506v5](https://arxiv.org/abs/1807.08506v5): Lemma 2.3, p. 12:5, with the remark after it, and its proof from Lemma 2.4, pp. 12:6–12:7.
