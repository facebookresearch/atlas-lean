# Projective model structure on symmetric spectra

Let $V$ be a left proper cellular symmetric monoidal model category and $C$ a left proper cellular $V$-model category. Fix a cofibrant object $T$ of $V$ and cellular generators $I,J$ of $C$ for the cofibrations and trivial cofibrations, respectively. Then $\mathrm{Sp}^\Sigma(C,T)$ carries a left proper cellular projective model structure:

- Weak equivalences and fibrations are those maps whose components in $C$ are weak equivalences and fibrations, respectively, in every degree.
- Cofibrations are the maps with the left lifting property against all maps that are trivial fibrations in every degree.

For the symmetric free functors $F_n$, the generating cofibrations and generating trivial cofibrations are, respectively,

$$
I_T=\bigcup_{n\ge 0}F_n(I),\qquad J_T=\bigcup_{n\ge 0}F_n(J).
$$

## Depends on

- [Cellular generating families](../cellular-generators.md)
- [Symmetric spectra as sphere modules](sphere-modules.md)
- [Free symmetric spectra and evaluation](free-evaluation.md)
- [Cofibrant generation data](../../../../not-yet-classified/cofibrant-generation-data.md)

## Proof depends on

- [Model-category recognition from generators](../../../model-category-recognition/of-generators.md)
- [Model structure on specified classes](../../../model-category-recognition/model-category-on-classes.md)
- [Weak preservation and functorial replacements](../../functorial-replacements.md)
- [Diagram models and Day convolution](../../diagram-models-realization.md)
- [Compactness of the free generating endpoints](../free-compactness.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, §7, standing hypotheses, Definition 7.1 and Theorem 7.2, pp. 30–31; Appendix A, Lemma A.2, Propositions A.4 and A.8 and Theorem A.9, pp. 42–45.
