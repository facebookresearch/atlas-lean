# Classical and MSO pebble transducers compute the same functions at each level

For each integer $k \ge 1$, the total functions between words over finite alphabets computed by [MSO pebble transducers](pebble-transducer-stack-discipline.md) with at most $k$ pebbles are exactly those computed by classical pebble transducers with the same bound. The head counts toward $k$ in both models; in the convention of Engelfriet and Maneth, the classical bound would be $k-1$ pebbles in addition to the head.

In the classical model, a finite-state machine reads a nonempty input starting with the head alone on its leftmost position. A transition observes the state and tests which pebbles are present, whether two present pebbles coincide, and their endpoint and letter predicates. It chooses a new state, appends a finite output word, and halts, moves the head one step left or right, pops the top pebble, or pushes a head on the leftmost position. An illegal operation or an infinite run is undefined; the machine has a separately specified output for the empty word. Totality in the equivalence means that it produces an output on every input word. In particular the one-pebble classical model is the two-way transducer.

## Depends on

- [Stack discipline for MSO pebble transducers](pebble-transducer-stack-discipline.md)

## Proof depends on

- [MSO instructions do not add power to deterministic two-way transducers](mso-instructions-in-two-way-transducers.md)
- [MSO-definable string transductions are exactly the deterministic two-way transductions](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/mso-transductions-are-two-way-transductions.md)

In Appendix C, when the first $k-1$ pebbles are fixed, their positions can be treated as letter marks for the one-head subcomputation. The first prerequisite supplies the exact step of removing the MSO instructions on this marked input. The general two-way equivalence is the level-one case; it does not by itself describe the replacement of the instructions in the intermediate machine.

## Expansion

The reduction to the marked-input subcomputations also uses MSO compositionality to evaluate the next configuration at nonmaximal height. Break out that part of Appendix C, including how the spare pebble computes the relevant MSO theories, before treating this equivalence as a single formalization task.

## Sources

- M. Bojańczyk, “On the growth rates of polyregular functions”, LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), Section 1 and footnote 1 (two-way transducers and counting the head), Lemma 3.2 and Appendix C, including Definition C.1 and the reduction with marked lower pebbles.
- J. Engelfriet and H. J. Hoogeboom, “MSO definable string transductions and two-way finite-state transducers”, *ACM Transactions on Computational Logic* 2(2), 2001, 216–254, [doi:10.1145/371316.371512](https://doi.org/10.1145/371316.371512); [arXiv:cs/9906007v1](https://arxiv.org/abs/cs/9906007v1), Section 2, Lemmas 6 and 8 and Theorem 9 (instruction elimination).
