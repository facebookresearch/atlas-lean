# Characterizations of models of real exponentiation and the Transfer Conjecture

Let $(K, \exp)$ be an o-minimal $\mathrm{EXP}$-field, let $T = \operatorname{Th}(K, \exp)$, and let $\mathcal{O}_v$ be the valuation ring of the natural valuation $v$ on $K$. For any complete o-minimal theory $T \supseteq T_{\mathrm{rcf}}$ in a language expanding $\mathcal{L}_{\mathrm{or}}$ and any model $\mathcal{K} \models T$, a convex subring $V \subseteq K$ is called *$T$-convex* if $f(V) \subseteq V$ for every $0$-definable continuous function $f : K \to K$.

1. For an o-minimal $\mathrm{EXP}$-field $(K, \exp)$ with $T = \operatorname{Th}(K, \exp)$, the following conditions are equivalent:
    - $(K, \exp) \equiv \mathbb{R}_{\exp}$ (that is, $(K, \exp) \models T_{\exp}$);
    - $(\overline{K}, \overline{\exp}) \equiv (K, \exp)$;
    - $(\overline{K}, \overline{\exp}) \preceq (K, \exp)$ (that is, $(\overline{K}, \overline{\exp})$ admits an elementary $\mathcal{L}_{\exp}$-embedding into $(K, \exp)$);
    - $\mathcal{O}_v$ is $T$-convex;
    - the unique prime model $(\operatorname{dcl}(\emptyset; (K, \exp)), \exp)$ of $(K, \exp)$ is archimedean.
2. The *Transfer Conjecture for $\mathrm{EXP}$-fields* is the statement that every o-minimal $\mathrm{EXP}$-field is elementarily equivalent to $\mathbb{R}_{\exp}$. The following statements are equivalent:
    - the Transfer Conjecture for $\mathrm{EXP}$-fields holds;
    - $T_{\mathrm{dc}} \vdash T_{\exp}$;
    - $T_{\mathrm{dc}}$ is complete;
    - every o-minimal $\mathrm{EXP}$-field satisfies any one of the equivalent conditions in (1).

    In particular, conditionally on the Transfer Conjecture for $\mathrm{EXP}$-fields, the computable axiom set $T_{\mathrm{dc}}$ axiomatizes the complete theory $T_{\exp}$, making $T_{\exp}$ decidable; without the Transfer Conjecture, $T_{\mathrm{dc}}$ supplies only a computable axiom set (a recursively enumerable set of consequences), not a decision procedure for $T_{\exp}$.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

- [Recursive axiomatization of o-minimal EXP-fields](recursive-axiomatization-of-o-minimal-exp-fields.md): shows that the computable axiom set $T_{\mathrm{dc}}$ axiomatizes the class of o-minimal $\mathrm{EXP}$-fields
- [Definable closure as an elementary substructure and prime model in o-minimal structures](definable-closure-elementary-substructure-and-prime-model.md): identifies $(\operatorname{dcl}(\emptyset; (K, \exp)), \exp)$ as the unique prime model of $(K, \exp)$
- [Residue exponential field of an o-minimal EXP-field](residue-exponential-field-of-o-minimal-exp-field.md): shows $(\overline{K}, \overline{\exp}) \preceq \mathbb{R}_{\exp}$ and that every o-minimal archimedean $\mathrm{EXP}$-field embeds elementarily into $\mathbb{R}_{\exp}$
- [Decidable Consequences of re](../../undecidable-theories/decidable-consequences-of-re.md): a complete recursively axiomatized first-order theory is decidable

## Remarks

In part (1), the implication from $(K, \exp) \equiv \mathbb{R}_{\exp}$ to $T_{\exp}$-convexity of $\mathcal{O}_v$ and thence to $(\overline{K}, \overline{\exp}) \preceq (K, \exp)$ uses exponential boundedness of $\mathbb{R}_{\exp}$ (Krapp 2019, Doctoral Thesis, Proposition 4.63 and Corollary 4.64, p. 79, citing van den Dries and Miller 1994, Proposition 9.2 (not read; unverified)) and the existence of an elementary section for $T$-convex subrings (Theorem 4.68, p. 80, citing van den Dries and Lewenberg 1995, p. 75 (not read; unverified)); existence and uniqueness of the prime model $(\operatorname{dcl}(\emptyset; (K, \exp)), \exp)$ use Pillay and Steinhorn (1986, Theorem 5.1 (not read; unverified)).

The source's claims beyond the statement above. Krapp (2019, Doctoral Thesis, §4.3, Observation 4.54, pp. 74–75; Observation 4.56, p. 76; Chapter 9, Proposition 9.1, p. 211) adds two further conditions equivalent to $(K, \exp) \equiv \mathbb{R}_{\exp}$ for an o-minimal $\mathrm{EXP}$-field: that $(K, \exp)$ is model complete and models $T_{\exp}^\exists \cup T_{\exp}^\forall$, and that $(K, \exp)$ embeds densely into some model of $T_{\exp}$; and shows that the Transfer Conjecture for $\mathrm{EXP}$-fields is equivalent to the specialization of van den Dries's general transfer conjecture (not read; unverified) to sentences of the form $\mathrm{EXP} \to \varphi$ in $\mathcal{L}_{\exp}$.

## Sources

- L. S. Krapp, "Value Groups and Residue Fields of Models of Real Exponentiation", *Journal of Logic and Analysis* 11:1 (2019), 1–23, doi:10.4115/jla.2019.11.1 (<https://kops.uni-konstanz.de/handle/123456789/54697>, direct PDF <https://kops.uni-konstanz.de/server/api/core/bitstreams/89b7c4e7-8f76-4853-a9aa-3e51be06c279/content>): §3, Remark 3.4(3), Conjecture 3.5, and Proposition 3.6, p. 9.
- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.3, Observation 4.54, Proposition 4.55, and Observation 4.56, pp. 74–76; §4.4, Definition 4.66, Proposition 4.67, Theorem 4.68, and Corollaries 4.69–4.70, pp. 79–81; §4.5, Proposition 4.75 and Corollaries 4.76–4.77, pp. 85–86; Chapter 9, Propositions 9.1–9.2, pp. 211–212.
