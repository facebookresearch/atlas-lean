# The finite MV-chains and the standard MV-algebra have the same local modal logic but different transitive ones

Let $[0,1]_{\mathrm{Ł}}$ be the [standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md), and for $n \geq 1$ let $MV_n$ be its subalgebra with universe $\{0, \frac{1}{n}, \dots, \frac{n}{n}\}$. Let $K_{\mathrm{Ł}}$ be the class of [safe](../modal-many-valued-logics/safe-kripke-model.md) $[0,1]_{\mathrm{Ł}}$-Kripke models and $K_{\omega\mathrm{Ł}}$ the class of safe $MV_n$-Kripke models for $n \geq 1$, and let $4K_{\mathrm{Ł}}$ and $4K_{\omega\mathrm{Ł}}$ be their [transitive members](transitive-safe-kripke-models.md). For [local consequence](../modal-many-valued-logics/local-consequence.md) between finite sets $\Gamma$ of [many-valued modal formulas](../modal-many-valued-logics/modal-formula.md) and formulas $\varphi$:

1. $\Gamma \vdash^l_{K_{\omega\mathrm{Ł}}} \varphi$ if and only if $\Gamma \vdash^l_{K_{\mathrm{Ł}}} \varphi$;
2. $\Gamma \vdash^l_{4K_{\mathrm{Ł}}} \varphi$ implies $\Gamma \vdash^l_{4K_{\omega\mathrm{Ł}}} \varphi$, and for some $\Gamma$ and $\varphi$ the converse fails.

The page assumes that $n \geq 1$ in the source's class $\{MV_n : n \in \omega\}$, for which $MV_n$ has the $n + 1$ elements above.

## Remarks

The source states: "**Corollary 4.7.** *$\vdash_{\mathbb{K}_{\omega\mathrm{Ł}}}$ coincides with $\vdash_{\mathbb{K}_{\mathrm{Ł}}}$, while $\vdash_{4\mathbb{K}_{\omega\mathrm{Ł}}}$ is strictly stronger than $\vdash_{4\mathbb{K}_{\mathrm{Ł}}}$.*" (p. 17), after: "It is well known that at a propositional level, the two logics coincide (see eg. [20]). This fact, in combination with Lemma 4.4 above, give us a direct proof of the fact that the (minimal) local modal logic arising from $\mathbb{K}_{\mathrm{Ł}}$ and the one arising from $\mathbb{K}_{\{MV_n \colon n \in \omega\}}$ coincide too." (p. 16), and "Surprisingly enough, the corresponding transitive logics do not coincide, as the following construction shows." (p. 16).

The source's claims beyond the statement above. The source states: "A consequence of this fact is that it cannot exist a set of axioms and rules $G4$ such that both", "the extension of $\vdash_{\mathbb{K}_{\mathrm{Ł}}}$ with $G4$ coincides with $\vdash_{4\mathbb{K}_{\mathrm{Ł}}}$, and", "the extension of $\vdash_{\mathbb{K}_{\omega\mathrm{Ł}}}$ with $G4$ coincides with $\vdash_{4\mathbb{K}_{\omega\mathrm{Ł}}}$.", and "In particular, usual axiom $4 \colon \square\varphi \to \square\square\varphi$ is no longer enough to characterize transitive models of the class in at least one of the previous cases." (p. 17).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [The standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Local consequence in many-valued Kripke models](../modal-many-valued-logics/local-consequence.md)
- [Transitive safe many-valued Kripke models](transitive-safe-kripke-models.md)

## Proof depends on

- [A transitive local consequence that holds over the finite MV-chains but not over the standard MV-algebra](finite-mv-chains-separate-transitive-consequence.md)

## Expansion

Clause 1 rests in the source (p. 16) on two steps, neither of which has a page:

1. the coincidence of finitary propositional Łukasiewicz consequence over $[0,1]_{\mathrm{Ł}}$ and over the algebras $MV_n$, which the source cites from Hájek (reference [20]);
2. Lemma 4.4 (p. 15), with its converse construction of a model over a large enough $MV_n$ (p. 16); this is step 3 of the proof on the page on [decidability over the standard MV-algebra](standard-lukasiewicz-local-consequence-decidable.md), and, as printed, it does not hold for models with a world that has no successor.

A good expansion adds pages for them, each on a settling source and shared with that page.

## Sources

- A. Vidal, "On transitive modal many-valued logics", *Fuzzy Sets and Systems* 407:97–114, 2021, [doi:10.1016/j.fss.2020.01.011](https://doi.org/10.1016/j.fss.2020.01.011); read as [arXiv:1904.01407v1](https://arxiv.org/abs/1904.01407v1), whose numbering and page numbers are used here: Section 2, pp. 3–5 (the algebras and classes), and Section 4, pp. 15–17 (Lemma 4.4, the coincidence of the minimal logics, Lemma 4.6 and Corollary 4.7).
