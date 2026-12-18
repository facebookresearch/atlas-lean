# The sets-as-trees model of ZFC in type theory

Werner's Theorem 19 gives an encoding of ZFC in the calculus of inductive constructions written $\mathrm{CCI}_3$ in its statement, assuming excluded middle and the level-three principles $\mathrm{TTDA}_3$ and $\mathrm{TTCA}_3$. Sets are represented by well-founded trees with extensional equality. This is a theorem about interpretation in the specified type theory, not the assertion that ZFC proves its own consistency.

## Depends on


- [ZFC as a first-order theory](zermelo-fraenkel-axioms/zfc-axioms.md).
- [The type of well-founded set trees](type-indexed-set-trees.md)
- [Extensional equality of set trees](set-tree-extensional-equality.md)
- [Membership in a set tree](set-tree-membership.md)
- [The type-theoretic description axiom](type-theoretic-description-axiom.md)

## Proof depends on

Werner's encodings of Zermelo set theory (Theorem 17) and ZF (Theorem 18), and the extensional choice construction in §4.5. These need distinct prerequisites as described below.

## Expansion

Specify the host calculus for Theorem 19, including its inductive rules, the role of impredicative propositions, the universe levels used by the tree interpretation, excluded middle, and the level-three type-theoretic choice principle. The type-theoretic description axiom is stated separately and is used at level three.

Using the linked ZFC theory, spell out the first-order language with equality and membership, and the axiom sentences, including separation and replacement with parameters and one precise form of set-theoretic choice. The carrier and the two atomic relations are defined by the tree pages. Show that extensional equality is an equivalence relation and that membership respects it in both arguments, then give the first-order satisfaction interpretation.

Give a separate satisfaction result for each axiom or schema of the chosen presentation, connecting the host constructions to first-order semantics. In particular, separation and replacement must cover every first-order formula with parameters, not merely predicates or functions of the host. Account for the Zermelo and ZF stages and the extensional choice argument before stating that the resulting structure models ZFC.

Define images under host functions only for functions preserving extensional equality. State and justify separately the host-choice argument for the admissibility of arbitrary host functions for replacement: admissibility is not first-order definability and does not replace the first-order replacement schema.

Treat Aczel’s interpretation of constructive set theory in predicative Martin-Löf type theory as a separate statement.

## Sources

- B. Werner, [“Sets in Types, Types in Sets”](https://www.lix.polytechnique.fr/Labo/Benjamin.Werner/publis/tacs97.pdf), TACS 1997, Definitions 12 and 14 (type-theoretic description and choice); §§4.4–4.5, Theorems 17–19 (the three encodings), author PDF pp. 13–14.
