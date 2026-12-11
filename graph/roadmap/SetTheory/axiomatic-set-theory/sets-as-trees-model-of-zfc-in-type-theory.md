# The sets-as-trees model of ZFC in type theory

Werner's Theorem 19 gives an encoding of ZFC in the calculus of inductive constructions written $\mathrm{CCI}_3$ in its statement, assuming excluded middle and the level-three principles $\mathrm{TTDA}_3$ and $\mathrm{TTCA}_3$. Sets are represented by well-founded trees with extensional equality. This is a theorem about interpretation in the specified type theory, not the assertion that ZFC proves its own consistency.

## Depends on

- [ZFC as a first-order theory](zermelo-fraenkel-axioms/zfc-axioms.md).

## Proof depends on

Werner's encodings of Zermelo set theory (Theorem 17) and ZF (Theorem 18), and the extensional choice construction in §4.5. These need distinct prerequisites as described below.

## Expansion

A sound expansion fixes the host type theory and its principles (the impredicative sort of
propositions, the universe levels used, excluded middle and the two type-theoretic axioms), the
first-order language of set theory, the axioms of ZFC as a set of sentences with the separation and
replacement schemata stated with parameters and one chosen form of choice, and the structure of these
sets with membership. It then has separate pages for each axiom or schema holding in that structure,
translating set operations of the host into first-order satisfaction (separation and replacement for
every first-order formula with parameters, not only for predicates or functions of the host), and for
the statement that the structure is a model of ZFC. Images of sets under functions of the host are
defined only for functions that respect extensional equality. That every function of the host is
admissible for replacement, which uses the host's choice, is not first-order definability and must
not replace the replacement schema. In Aczel's original, predicative setting (Martin-Löf type
theory) the construction interprets constructive set theory instead; that is a separate statement.

## Sources

- B. Werner, [“Sets in Types, Types in Sets”](https://www.lix.polytechnique.fr/Labo/Benjamin.Werner/publis/tacs97.pdf), TACS 1997, Definitions 12 and 14 (type-theoretic description and choice); §§4.4–4.5, Theorems 17–19 (the three encodings), author PDF pp. 13–14.
