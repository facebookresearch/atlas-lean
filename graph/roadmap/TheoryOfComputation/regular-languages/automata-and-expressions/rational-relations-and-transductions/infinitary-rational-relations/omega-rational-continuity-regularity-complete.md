# Regularity of an ω-rational continuity set is Π¹₁-complete

Fix an effective coding of finite Büchi transducers. For a code $z$ whose transducer accepts a functional relation, let $F_z$ be the [partial ω-rational function](infinitary-rational-relations-and-omega-rational.md) it defines. Write $C(F_z)$ for the points of its domain where it is continuous in the relative prefix topology, so the test for continuity at an input varies only the inputs in the domain.

The set of codes of functional Büchi transducers for which $C(F_z)$ is a regular ω-language (accepted by a Büchi automaton) is [$\Pi^1_1$-complete](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) under total computable injective reductions. Invalid codes and nonfunctional transducer codes are outside this set. The result concerns regular ω-languages, not the separate question for context-free ω-languages.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Regularity of an ω-rational continuity set is in Π¹₁](omega-rational-continuity-regularity-membership.md)
- [From regular-language ω-PCP to nonregularity of continuity sets](omega-pcp-to-continuity-set-nonregularity.md)
- [The infinite PCP in a regular ω-language is Σ¹₁-complete](../../../../undecidable-problems/post-correspondence-problem/infinite-pcp-in-a-regular-omega-language-is.md)

## Proof outline

Membership is the automaton-code argument. For hardness, the injective reduction sends positive infinite-PCP instances to the **complement** of the regularity index set, so it sends the complement of the $\Sigma^1_1$-complete problem to the regularity index set. Earlier undecidability and the separate context-free question are treated in Theorems 4.8 and 4.11, respectively.

## Sources

- O. Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7):1481–1497 (2012), [DOI](https://doi.org/10.1142/S0129054112400606). Locators in [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1): Theorem 4.9 and Lemma 4.10; see also Theorems 4.8 and 4.11.
