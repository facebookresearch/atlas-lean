# Nonemptiness of alternating tree register automata with weak acceptance over infinite data trees is co-r.e.-complete

Over data trees that may be infinite, with the weak acceptance mechanism in place of acceptance by final runs, nonemptiness of forward alternating tree automata with one register is undecidable: it is complete for the co-recursively-enumerable predicates.

Fix the automata of [forward alternating tree automata with one register](forward-alternating-tree-register-automata.md). Over finite data trees, a run is accepting when only final states occur in the configuration at each leaf. Over data trees that may be infinite, the automata are equipped instead with the *weak acceptance* mechanism of Muller, Saoudi and Schupp, the mechanism used for alternating one-register automata on data $\omega$-words (see [nonemptiness of alternating one-register automata on data ω-words is undecidable](nonemptiness-of-alternating-one-register.md)): the states are partitioned into components with a partial order such that every transition from a state of a component leads only to states of the same or of a smaller component, each component is marked accepting or rejecting, and an infinite branch of a run is accepting exactly when the component in which it eventually stays is accepting.

**Theorem (Jurdziński and Lazić).** Nonemptiness of ATRA$_1$ with weak acceptance over data trees, which may be infinite, is co-r.e.-complete: the set of such automata that accept at least one data tree is co-recognizable, and every co-recursively-enumerable predicate reduces to it. In particular the problem is undecidable.

## Depends on

- [Forward alternating tree automata with one register](forward-alternating-tree-register-automata.md)
- [Co-recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonemptiness of alternating one-register automata on data ω-words is undecidable](nonemptiness-of-alternating-one-register.md)

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: the "Contribution" part of the introduction, which says that the undecidability over infinite data words carries over, and the remark closing Section 3, which states that the translations of that section extend to infinite trees, with weak acceptance for the automata and Büchi acceptance for the tree automata with incrementing counters, and that nonemptiness is then co-r.e.-complete.
- The weak acceptance mechanism is that of D. E. Muller, A. Saoudi and P. E. Schupp, "Alternating automata, the weak monadic theory of the tree, and its complexity", in *Automata, Languages and Programming*, 13th International Colloquium (ICALP), Lecture Notes in Computer Science 226, Springer, 1986, pp. 275–283, cited by the source beside the copy read and not read here.
