# Cuspidal regular algebraic representations of GLₙ are cohomological after a quadratic twist

Fix a number field $F$ and a representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ that is cuspidal automorphic and [regular algebraic](algebraic-and-regular-automorphic-representations-of-gl-n.md). Then there is a continuous [idele class character](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/hecke-characters/is-idele-class-char.md) $\eta$ of $F$ with $\eta^2 = 1$ such that $\pi \otimes (\eta \circ \det)$ is [cohomological](cohomological-automorphic-representations-of-gl-n.md).

## Depends on

- [Algebraic and regular automorphic representations of GLₙ](algebraic-and-regular-automorphic-representations-of-gl-n.md)
- [Cohomological automorphic representations of GLₙ](cohomological-automorphic-representations-of-gl-n.md)
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for cuspidal representations
- [Idele class characters](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/hecke-characters/is-idele-class-char.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The proof is in Clozel's article (Lemme 3.14) (not read; unverified); Buzzard and Gee report the result without giving a proof. A good expansion reads Clozel's proof, states its steps as pages and links them under Proof depends on.

## Sources

- K. Buzzard and T. Gee, "The conjectural connections between automorphic representations and Galois representations", in *Automorphic Forms and Galois Representations*, Cambridge University Press, 2014, pp. 135–187, https://doi.org/10.1017/CBO9781107446335.006 (not read; unverified); read in arXiv:1009.0785v3 (2015), https://arxiv.org/abs/1009.0785v3, the authors' version with the same title, whose locators are given: §7.2, p. 37, which states the result for regular C-algebraic representations of $\mathrm{GL}_n$ and attributes it to Lemme 3.14 of Clozel's article.
- L. Clozel, "Motifs et formes automorphes : applications du principe de fonctorialité", in *Automorphic Forms, Shimura Varieties, and L-functions*, Vol. I, Perspectives in Mathematics 10, Academic Press, 1990, pp. 77–159, Lemme 3.14 (not read; unverified).
- Provenance: Alpöge's Lean code in the repository leanprover-community/riemann-hypothesis, commit
  79c751e0b0a5ea3bbfc20198c852fa85f28661e6
  (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>),
  whose README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0,
  states a form of this result over totally complex and CM fields as
  `GlobalTheory.Published.ClozelCohomological`.
