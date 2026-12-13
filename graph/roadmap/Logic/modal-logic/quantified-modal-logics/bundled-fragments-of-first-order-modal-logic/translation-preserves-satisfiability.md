# A prenex sentence over one binary relation is satisfiable iff its translation is constant domain satisfiable

Let $R$ be a binary relation symbol, and let $\alpha = Q_1 x_1\, Q_2 x_2 \cdots Q_n x_n\, \beta$, with $\beta$ quantifier-free, be a prenex sentence of first-order logic without equality, constants and function symbols whose only relation symbol is $R$ (a sentence of the [prefix-vocabulary class](../../../first-order-logic/undecidable-prefix-classes/prefix-vocabulary-classes.md) $[\mathrm{all}, (0, 1), (0)]$ written with $R$). Let $\varphi_\alpha$ be its [translation into the ∀□ bundled fragment](translation-of-prenex-sentences.md). Then $\alpha$ is satisfiable, that is, true in some structure $(D, I)$ formed by a non-empty set $D$ and a relation $I \subseteq D \times D$ interpreting $R$, if and only if $\varphi_\alpha$ is [satisfiable over constant domain models](satisfiability-over-constant-domain-models.md).

## Remarks

The source states: "Theorem 6. For any FO($R$) sentence $\alpha := Q_1x_1Q_2x_2 \cdots Q_nx_n\beta$ in prenex normal form, $\alpha$ is satisfiable iff $\varphi_\alpha$ is constant domain satisfiable." (p. 43:7), where "FO($R$)" is "the first order logic with only variables as terms and no equality, and the single binary predicate $R$" (p. 43:6). Its proof takes a model of $\alpha$ as "$(D, I) \models \alpha$ where $I \subseteq (D \times D)$ is the interpretation for $R$" (p. 43:7).

## Depends on

- [Prefix-vocabulary classes](../../../first-order-logic/undecidable-prefix-classes/prefix-vocabulary-classes.md)
- [Translation of prenex sentences over one binary relation into the ∀□ bundled fragment](translation-of-prenex-sentences.md)
- [Validity and satisfiability of B-FOML formulas](satisfiability-over-constant-domain-models.md)

## Proof depends on

None.

## Sources

- A. Padmanabha, R. Ramanujam and Y. Wang, "Bundled fragments of first-order modal logic: (un)decidability", in *38th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2018)*, LIPIcs 122, 43:1–43:20, 2018, doi:[10.4230/LIPIcs.FSTTCS.2018.43](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.43), read in the publisher's open-access copy, whose page numbers are used: Section 3, p. 43:6 ($\mathrm{FO}(R)$), and Theorem 6 with its proof, pp. 43:7–43:9.
