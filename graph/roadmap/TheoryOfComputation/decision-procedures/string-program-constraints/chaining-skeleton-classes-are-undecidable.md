# Chaining skeleton classes are undecidable

For a fixed relation-concatenation skeleton with a chain, satisfiability over all choices of relations and side constraints is undecidable; hence, among classes given by a skeleton, exactly the chain-free ones are decidable.

Use the string formulas, splitting graphs and chains of [chain-free string constraints](chain-free-string-constraints.md). For a conjunctive formula, its *skeleton* is what remains after deleting its membership and length constraints and forgetting which relation each relational constraint uses: the ordered list of pairs of terms $(t, t')$ of its relational constraints, with their variable occurrences. Whether a formula has a chain depends only on its skeleton.

1. For every skeleton with a chain, satisfiability is undecidable for the class of formulas with that skeleton, in which the transducers and the membership and length constraints vary freely and the alphabet may be extended by a fresh delimiter letter.
2. So, among classes given by a skeleton, exactly the chain-free ones are decidable. This is a statement about classes, not about single formulas: a particular formula with a chain may well be decidable on its own.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)

## Proof depends on

- [Diagonal transducer constraints are undecidable](diagonal-transducer-constraints-are-undecidable.md)
- [Chain-free and weakly chaining string constraints are decidable](chain-free-and-weakly-chaining-string-constraints-are-decidable.md)

## Expansion

Item 1 (Lemma 1 and its proof, Section 4 of the extended report): from a minimal chaining subset of the constraints of the skeleton, an instance $T(x, x)$ is encoded with the same skeleton by delimiting the variables along the chain with a fresh letter, forcing all other variables to be empty, using $T$ for one relation of the chain and the identity for the others, and $\Sigma^* \times \Sigma^*$ for the remaining relations. The conference version states the lemma for "every given skeleton class", while the sentence after it and the extended report make clear it concerns chaining skeleton classes; the extended report contains the proof.

Item 2: a class whose skeleton is chain-free consists of chain-free formulas, which are [decidable](chain-free-and-weakly-chaining-string-constraints-are-decidable.md), and a class whose skeleton has a chain is undecidable by item 1. The source draws this conclusion in the sentence after Lemma 1.

## Sources

- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, "Chain-free string constraints", Automated Technology for Verification and Analysis (ATVA 2019), Lecture Notes in Computer Science 11781, Springer, 2019, pp. 277–293, doi:[10.1007/978-3-030-31784-3_16](https://doi.org/10.1007/978-3-030-31784-3_16): Section 4 (relation-concatenation skeletons, skeleton classes, Lemma 1 and the sentence after it); extended technical report arXiv:2307.03970v1 (author list there run together as "Mohamed Faouzi Atig Bui Phi Diep"), <https://arxiv.org/abs/2307.03970v1>: Section 4 (skeleton classes, Lemma 1 and its proof).
