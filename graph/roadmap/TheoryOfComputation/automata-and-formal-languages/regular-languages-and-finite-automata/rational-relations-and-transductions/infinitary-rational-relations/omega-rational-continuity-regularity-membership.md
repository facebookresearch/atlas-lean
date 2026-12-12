# Regularity of an ω-rational continuity set is in Π¹₁

Fix an effective coding of finite Büchi transducers by natural numbers. For a code $z$ whose transducer accepts a functional relation, write $F_z$ for the [partial ω-rational function](infinitary-rational-relations-and-omega-rational.md) it defines. Let $C(F_z)$ consist of the points of its domain at which it is continuous in the relative prefix topology. Define

$$
A=\{z\in\mathbb N : z\text{ codes a functional Büchi transducer and }C(F_z)\text{ is accepted by a Büchi automaton}\}.
$$

The index set $A$ is in [$\Pi^1_1$](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md). Invalid codes and codes of nonfunctional transducers are outside $A$.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Relative continuity in the prefix topology](../part-02/continuous-at-subtype-iff-prefix.md)
- [Computable projections](../part-02/computable-projections.md), to recognize the output image of a prefix cylinder.
- [Correctness of the Büchi emptiness test](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/is-empty-b-iff.md).
- [Tm2 Decidable functional](../part-02/tm2-decidable-functional.md), for the decidable condition on transducer codes.
- The uniform arithmetical membership test for a regular ω-language with the infinite word as oracle (used in Lemmas 4.7 and 4.10).

## Proof outline

For each input prefix and requested output length, ask whether the output image of the input cylinder, restricted to the domain, is contained in some cylinder of that output length. Its truth is decidable: intersect the transducer with the input cylinder and take its output projection. For each possible output prefix of the requested length, test whether the projected language intersected with the complement of that prefix cylinder is empty. For an input in the domain the image contains its actual output, so the cylinder test for every output length and some input length characterizes continuity there. Thus membership in $C(F_z)$ is arithmetical in the word, uniformly in $z$; the domain test is arithmetical as well. To test regularity, existentially quantify over a Büchi automaton **code**, then universally quantify over infinite input words and compare its language membership with membership in $C(F_z)$. The code quantifier does not add a function-quantifier alternation.

## Sources

- O. Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7):1481–1497 (2012), [DOI](https://doi.org/10.1142/S0129054112400606). Locators in [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1): Theorem 4.3 and Lemmas 4.7 and 4.10.
