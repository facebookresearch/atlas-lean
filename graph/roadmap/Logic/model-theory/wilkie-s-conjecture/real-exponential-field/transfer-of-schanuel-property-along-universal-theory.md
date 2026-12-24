# Transfer of the Schanuel property along universal theories of o-minimal EXP-fields

1. An ordered exponential field $(K, \exp)$ has the Schanuel property (meaning $\delta(a_1, \dots, a_n) \ge 0$ for all $n \ge 0$ and all $(a_1, \dots, a_n) \in K^n$) if and only if for every integer $n \ge 1$ and every $\mathbb{Q}$-linearly independent tuple $(a_1, \dots, a_n) \in K^n$,

    $$
    \operatorname{td}_{\mathbb{Q}}\bigl(a_1, \dots, a_n, \exp(a_1), \dots, \exp(a_n)\bigr) \ge n.
    $$

    (For $n = 0$, the empty tuple satisfies $\delta() = 0 \ge 0$ unconditionally.) Moreover, if $(K, \exp)$ has the Schanuel property, then every ordered exponential subfield $(F, \exp) \subseteq (K, \exp)$ also has the Schanuel property.
2. Let $(K_2, \exp_2)$ be an o-minimal $\mathrm{EXP}$-field having the Schanuel property. Then:
    - every model $(K_0, \exp_0) \models \operatorname{Th}(K_2, \exp_2)$ has the Schanuel property; and
    - every ordered exponential field $(K_1, \exp_1)$ satisfying $\operatorname{Th}_\forall(K_2, \exp_2)$ has the Schanuel property.

    In particular, taking $(K_2, \exp_2) = \mathbb{R}_{\exp}$, the real Schanuel conjecture holds if and only if every ordered exponential field satisfying $T_{\exp}^\forall = \operatorname{Th}_\forall(\mathbb{R}_{\exp})$ has the Schanuel property.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)
- [Schanuel predimension, the Schanuel property, and essential counterexamples](schanuel-predimension-and-schanuel-property.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../compactness-theorem-for-first-order-logic.md): applied to $\operatorname{Th}(K_2, \exp_2) \cup \operatorname{Diag}(K_1, \exp_1)$ (the complete theory of $(K_2, \exp_2)$ together with the quantifier-free atomic diagram of $(K_1, \exp_1)$; Krapp 2019, Doctoral Thesis, Lemma A.2.16, p. 223, and Definition A.2.19–Lemma A.2.20, p. 224) to embed $(K_1, \exp_1) \models \operatorname{Th}_\forall(K_2, \exp_2)$ into a model of $\operatorname{Th}(K_2, \exp_2)$
- [Exponential algebraic closure as a pregeometry and essential counterexamples to the Schanuel property](exponential-algebraicity-pregeometry-and-schanuel-counterexamples.md): places any essential counterexample to the Schanuel property in a model $(K_0, \exp_0) \models \operatorname{Th}(K_2, \exp_2)$ inside the exponential algebraic closure of $\emptyset$
- [Embedding exponential algebraic closures and the prime model of real exponentiation](embedding-prime-model-of-real-exponentiation.md): embeds the exponential algebraic closure of $\emptyset$ in $(K_0, \exp_0)$ into $(K_2, \exp_2)$, establishing invariance of the Schanuel property across models of $\operatorname{Th}(K_2, \exp_2)$

## Remarks

In Krapp (2019, Doctoral Thesis, §4.6, Proposition 4.97 and Lemma 4.98, p. 95), Kirby's Proposition 7.2 (which uses free $E$-ring exponential polynomials) is combined with Krapp's Theorem 4.88 (which uses depth-$1$ exponential polynomials over $\mathbb{Z}$); as noted in Krapp (2024, *Bull. Lond. Math. Soc.* 56(3), §3, footnote 1, p. 910, citing Servi 2008, Proposition 4.5.4 (not read; unverified)), depth-$1$ exponential polynomials suffice in this setting. Krapp (2019, Doctoral Thesis, §4.6, Proposition 4.94 and Corollary 4.95, pp. 94–95) also gives an independent proof of the specialization to $(K_2, \exp_2) = \mathbb{R}_{\exp}$ via the uniform Schanuel conjecture of Kirby and Zilber (2014, p. 570 (not read; unverified)).

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.6, Lemmas 4.92–4.93, p. 93; Proposition 4.94 and Corollary 4.95, pp. 94–95; Proposition 4.97, Lemma 4.98, and Theorem 4.99, p. 95; Chapter 9, Proposition 9.6, p. 213; Appendix A.2, Lemma A.2.16, p. 223, and Definition A.2.19–Lemma A.2.20, p. 224.
