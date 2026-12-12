# Nonemptiness of alternating tree register automata with upward moves, leftward moves or two registers is undecidable

Forward alternating tree automata with one register move only downward and rightward; adding the inverse of either move, or a second register, makes nonemptiness over finite data trees undecidable, indeed hard for the recursively enumerable predicates.

Fix the automata of [forward alternating tree automata with one register](forward-alternating-tree-register-automata.md). The atoms of their transition formulas send a thread to the first child or to the next sibling of the current node, that is, downward or rightward; and a thread carries one register value. Consider three extensions of the model, each obtained by adding one capability to it:

- *upward moves*: atoms that send a thread to the parent, in the forest the data tree represents, of the current node — the move inverse to a downward one;
- *leftward moves*: atoms that send a thread to the previous sibling, in that forest, of the current node — the move inverse to a rightward one;
- *a second register*: threads that carry two data instead of one, which the transition function may compare with the datum of the current node and store into.

**Theorem (Jurdziński and Lazić).** Each of these three extensions makes nonemptiness over finite data trees undecidable, and more precisely hard for the recursively enumerable predicates: for each of the three, every recursively enumerable predicate $P$ many-one reduces to the problem of deciding, given an automaton of that extended model, whether it accepts some finite data tree. That is, for each such $P$ there is a total computable map $f$ sending an input $x$ to an automaton of the model, with $P(x)$ if and only if $f(x)$ accepts some finite data tree.

## Depends on

- [Forward alternating tree automata with one register](forward-alternating-tree-register-automata.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: the abstract and the "Contribution" part of the introduction, which state the theorem above and derive it from lower-bound results for register automata on data words, and Section 2.2 for the model it extends.
- The lower-bound results the source derives it from are F. Neven, T. Schwentick and V. Vianu, "Finite state machines for strings over infinite alphabets", *ACM Transactions on Computational Logic* 5(3), 2004, pp. 403–435, doi:[10.1145/1013560.1013562](https://doi.org/10.1145/1013560.1013562); C. David, "Mots et données infinies", M.S. thesis, Laboratoire d'Informatique Algorithmique: Fondements et Applications, Paris, 2004; and S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246). They are cited by the source beside the copy read, and were not read here.
