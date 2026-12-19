# Residue exponential field of an o-minimal EXP-field

1. Let $(K, \exp)$ be a definably complete (equivalently, o-minimal) $\mathrm{EXP}$-field, and let $v$ be the natural valuation on $K$ with valuation ring $\mathcal{O}_v$, valuation ideal $\mathcal{I}_v$, and archimedean ordered residue field $\overline{K} = \mathcal{O}_v / \mathcal{I}_v$ (canonically identified with a subfield of $\mathbb{R}$ via its unique order-preserving field embedding into $\mathbb{R}$). Then $\exp$ is $v$-compatible, and under this identification the induced residue exponential field $(\overline{K}, \overline{\exp})$ is an $\mathcal{L}_{\exp}$-substructure of $\mathbb{R}_{\exp}$ and in fact an elementary substructure of $\mathbb{R}_{\exp}$:

    $$
    (\overline{K}, \overline{\exp}) \preceq \mathbb{R}_{\exp}.
    $$

    In particular, $(\overline{K}, \overline{\exp})$ is an o-minimal $\mathrm{EXP}$-field, and in the degenerate archimedean case $(K, \exp) \cong (\overline{K}, \overline{\exp})$ embeds uniquely and elementarily into $\mathbb{R}_{\exp}$ (so every o-minimal archimedean $\mathrm{EXP}$-field is a model of $T_{\exp}$).
2. Let $F \subseteq \mathbb{R}$ be an archimedean ordered field. Then the following are equivalent:
    - $F$ is closed under $\exp_{\mathbb{R}}$ and $(F, \exp_{\mathbb{R}}) \preceq \mathbb{R}_{\exp}$;
    - there exists a non-archimedean model $(K, \exp) \models T_{\exp}$ whose residue field under the natural valuation (under the canonical identification $\overline{K} \subseteq \mathbb{R}$) equals $F$.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

- [Recursive axiomatization of o-minimal EXP-fields](recursive-axiomatization-of-o-minimal-exp-fields.md): equates definably complete $\mathrm{EXP}$-fields with o-minimal $\mathrm{EXP}$-fields
- [Definable closure as an elementary substructure and prime model in o-minimal structures](definable-closure-elementary-substructure-and-prime-model.md): shows that $\operatorname{dcl}(\overline{K}; \mathbb{R}_{\exp}) = \overline{K}$ implies $(\overline{K}, \overline{\exp}) \preceq \mathbb{R}_{\exp}$ (Krapp 2019, Doctoral Thesis, Lemma 4.39, pp. 66–67)
- [Reduction of quantifier-free, existential, and universal formulas to exponential polynomials](reduction-of-existential-and-universal-exp-theories.md): expresses any $0$-definable function $g(\bar{x}) = y$ in the model-complete structure $\mathbb{R}_{\exp}$ as $\exists \bar{z}\, p(\bar{x}, y, \bar{z}) = 0$ with $p \in \mathbb{Z}[\bar{x}, y, \bar{z}]_{\exp}$

## Remarks

Krapp's proof of $(\overline{K}, \overline{\exp}) \preceq \mathbb{R}_{\exp}$ (2019, *J. Log. Anal.* 11:1, Theorem 3.3, p. 8) uses the model completeness and o-minimality of $\mathbb{R}_{\exp}$ (citing Wilkie 1996 (not read; unverified)) and the criterion that $\exp$ is $v$-compatible iff $v(\exp(1) - 1) = 0$ (Lemma 3.1, p. 7, citing S. Kuhlmann 2000, Lemma 1.17 (not read; unverified)); the uniqueness of the elementary embedding in the archimedean case is recorded via Laskowski and Steinhorn (1995, Theorem 2.10 (not read; unverified)) in Krapp (2019, Doctoral Thesis, Corollary 4.32, pp. 63–64; 2019, *J. Log. Anal.* 11:1, Remark 3.4(1), pp. 8–9).

The source's claims beyond the statement above. Krapp (2019, Doctoral Thesis, Corollary 4.44, p. 70) observes as an immediate consequence of parts (1) and (2) that for every o-minimal $\mathrm{EXP}$-field $(K_1, \exp_1)$ there exists $(K_2, \exp_2) \models T_{\exp}$ with $(\overline{K_1}, \overline{\exp_1}) = (\overline{K_2}, \overline{\exp_2})$.

## Sources

- L. S. Krapp, "Value Groups and Residue Fields of Models of Real Exponentiation", *Journal of Logic and Analysis* 11:1 (2019), 1–23, doi:10.4115/jla.2019.11.1 (<https://kops.uni-konstanz.de/handle/123456789/54697>, direct PDF <https://kops.uni-konstanz.de/server/api/core/bitstreams/89b7c4e7-8f76-4853-a9aa-3e51be06c279/content>): §3, Lemma 3.1, Proposition 3.2, Theorem 3.3, Remark 3.4(1), Lemma 3.7, and Theorem 3.9, pp. 7–10.
- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.1.4, Corollary 4.32, pp. 63–64; §4.1.5, Proposition 4.33, Corollary 4.35, Lemma 4.39, Theorem 4.40, Corollary 4.41, Lemma 4.42, Theorem 4.43, and Corollary 4.44, pp. 64–70.
