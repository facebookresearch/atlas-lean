# Projective model structure on sequential spectra

Let $C$ be a cofibrantly generated model category with generating cofibrations $I$ and generating trivial cofibrations $J$. Let $G\dashv U$ be a Quillen endoadjunction of $C$. In $\mathrm{Sp}^{\mathbb N}(C,G)$ there is a cofibrantly generated model structure with the following classes:

- Weak equivalences and fibrations are tested at every level in $C$.
- A projective cofibration is a map having the left lifting property against every map that is a trivial fibration at every level.

The generating cofibrations and generating trivial cofibrations, respectively, are

$$
I_G=\bigcup_{n\ge 0}F_n(I),\qquad J_G=\bigcup_{n\ge 0}F_n(J),
$$

where $F_n$ is left adjoint to evaluation at $n$. If $C$ is left proper, this projective structure is left proper; if $C$ is right proper, it is right proper.

## Depends on

- [Sequential spectra for a Quillen endofunctor](spectra.md)
- [Free sequential spectra and evaluation](free-evaluation.md)
- [Cofibrant generation data](../../../../not-yet-classified/cofibrant-generation-data.md)

## Proof depends on

- [Limits and colimits of sequential spectra](limits-colimits.md)
- [Model-category recognition from generators](../../../model-category-recognition/of-generators.md)
- [Model structure on specified classes](../../../model-category-recognition/model-category-on-classes.md)
- [Weak preservation and functorial replacements](../../functorial-replacements.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, Definitions 1.8–1.9, Propositions 1.10 and 1.12, Corollary 1.13 and Theorem 1.14, pp. 7–8.
