# Decoding normalized marked derivations into Buszkowski rule extensions

Fix a finite set $\mathcal R$ of [Buszkowski rules](buszkowski-rule-extensions.md), and let $\mathcal G_{\mathcal R}$ be its set of [rule codes](buszkowski-rule-codes.md). Let $\mathcal S\subseteq\mathcal G_{\mathcal R}$, let $\Pi$ be a finite, possibly empty ordered list of formulas and $A$ a formula, all built from primitive types using only right division. Suppose the judgment $\mathcal S;\Pi\to A$ has a derivation in the [set-based calculus](right-division-marked-set-calculus.md) in which every marking step has as its immediate premise the conclusion of a right-division left step and removes the occurrence of the division formula introduced by that step. Then $\Pi\to A$ is derivable in $\mathbf L^*+\mathcal R$.

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Formulas coding Buszkowski rules](buszkowski-rule-codes.md)
- [Right-division calculus with a set of marked antecedent formulas](right-division-marked-set-calculus.md)

## Proof depends on

- [Cut is admissible for Buszkowski rule extensions](cut-admissibility.md)

## Expansion

A good expansion starts by checking the statement against the converse proof of Theorem 5 at the locator below. It then has a page for each of the two normalized configurations:

- for the code $(r/q)/p$, the derivation of $p\to r/q$ from the first-form rule and the two cuts;
- for the code $r/(p/q)$, the derivation of $p/q\to r$ from the second-form rule and the two cuts.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §4, converse proof of Theorem 5, recovery of the conclusion by admissible cuts in the two normalized configurations, p. 13 (not read; unverified).
