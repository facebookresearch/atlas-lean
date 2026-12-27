# Embedding exponential algebraic closures and the prime model of real exponentiation

1. Let $(K, E)$ be an o-minimal $\mathrm{EXP}$-field and let $B \subseteq K$. Then the depth-$1$ exponential algebraic closure $\operatorname{CL}_K^E(B)$ is an exponentially closed subfield of $K$, every Khovanskii system $S(\bar{x})$ over an $E$-ring $A \subseteq K$ has only finitely many solutions in $K$, and $\operatorname{CL}_K^E(B) \subseteq \operatorname{dcl}(B; (K, E))$.
2. If $(K, E) \models T_{\exp}$, then for every subset $B \subseteq K$,

    $$
    \operatorname{dcl}\bigl(B; (K, E)\bigr) = \operatorname{CL}_K^E(B).
    $$

    In particular, $(\operatorname{CL}_K^E(B), E) \preceq (K, E)$ and $(\operatorname{CL}_K^E(\emptyset), E)$ is the unique prime model $(P, \exp)$ of $T_{\exp}$.
3. Let $(K_1, E_1)$ and $(K_2, E_2)$ be o-minimal $\mathrm{EXP}$-fields such that $(K_2, E_2) \models \operatorname{Th}_\exists(K_1, E_1)$. Then there exists an $\mathcal{L}_{\exp}$-embedding of $(\operatorname{CL}_{K_1}^{E_1}(\emptyset), E_1)$ into $(K_2, E_2)$.
4. Let $(P, \exp)$ be the prime model of $T_{\exp}$ and let $(K, E)$ be an o-minimal $\mathrm{EXP}$-field. Then there exists an $\mathcal{L}_{\exp}$-embedding of $(P, \exp)$ into $(K, E)$ if and only if $(K, E) \models \operatorname{Th}_\exists(\mathbb{R}_{\exp})$. Assuming the real Schanuel conjecture, every o-minimal $\mathrm{EXP}$-field satisfies $\operatorname{Th}_\exists(\mathbb{R}_{\exp})$, and consequently $(P, \exp)$ embeds as an $\mathcal{L}_{\exp}$-substructure into every o-minimal $\mathrm{EXP}$-field (not necessarily elementarily).

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)
- [Khovanskii systems and exponential algebraic closure](khovanskii-systems-and-exponential-algebraic-closure.md)
- [Schanuel predimension, the Schanuel property, and essential counterexamples](schanuel-predimension-and-schanuel-property.md)

## Proof depends on

- [Definable closure as an elementary substructure and prime model in o-minimal structures](definable-closure-elementary-substructure-and-prime-model.md): provides $(\operatorname{dcl}(B; (K, E)), E) \preceq (K, E)$ via definable Skolem functions and identifies $(\operatorname{dcl}(\emptyset; (K, E)), E)$ as the unique prime model of $\operatorname{Th}(K, E)$
- [Definable closure in locally polynomially bounded structures (Jones–Wilkie)](definable-closure-in-locally-polynomially-bounded-structures.md): applied to $(K, \{E\}) \models T_{\exp}$ to establish $\operatorname{dcl}(B; (K, E)) = \operatorname{CL}_K^E(B)$ in part (2)
- [Embedding countably infinite existentially-finitely-covered substructures](embedding-existentially-finite-substructures.md): applied to $\mathcal{A} = (K_1, E_1)$, $\mathcal{B} = (K_2, E_2)$, and $\mathcal{A}' = (\operatorname{CL}_{K_1}^{E_1}(\emptyset), E_1)$ with $\theta(x) \equiv \exists \bar{y}\, S(x, \bar{y})$ to prove part (3)
- [Reduction of quantifier-free, existential, and universal formulas to exponential polynomials](reduction-of-existential-and-universal-exp-theories.md): used in Krapp (2019, Doctoral Thesis, Proposition 4.57, pp. 76–77) to pass from $T_{\exp}^\exists(\mathrm{pol})$ to $T_{\exp}^\exists$ over $T_{\mathrm{rcf}}$
- Finiteness of definably connected components in $K^n$ and the o-minimal implicit function theorem (Krapp 2024, §3, Lemma 3.3, pp. 910–911, citing van den Dries 1998, §3.2 and p. 113 (not read; unverified)): show that every Khovanskii system over an $E$-ring in an o-minimal $\mathrm{EXP}$-field has finitely many isolated solutions

## Remarks

In part (1), finiteness of solutions to a Khovanskii system uses the implicit function theorem and finiteness of connected components in o-minimal structures (Krapp 2024, p. 910–911, citing van den Dries 1998, §3.2 and p. 113 (not read; unverified)). In part (2), Krapp (2024, p. 911) derives $\operatorname{dcl}(B; (K, E)) = \operatorname{CL}_K^E(B)$ from Jones and Wilkie (2008, Theorem 4.2 in the published version; Theorem 3.2, p. 9 of `arXiv:math/0701523v2`) applied to the locally polynomially bounded structure $(K, \{E\})$, and also gives a proof in Krapp (2019, Doctoral Thesis, Proposition 4.84, pp. 88–89) from Macintyre and Wilkie (1996, Theorem 2.1 (not read; unverified)). The conditional step in part (4) (that under the real Schanuel conjecture every o-minimal $\mathrm{EXP}$-field satisfies $\operatorname{Th}_\exists(\mathbb{R}_{\exp})$) is Krapp (2024, Fact 4.2, p. 912) and Krapp (2019, Doctoral Thesis, Proposition 4.57, pp. 76–77), citing Servi (2008, pp. 104, 108 (not read; unverified)) and Macintyre and Wilkie (1996, pp. 462 ff. (not read; unverified)).

Krapp (2024, p. 910) uses the smallest $E$-ring $\mathbb{Z}^E$ in $\operatorname{CL}_K^E(\emptyset)$, while Krapp (2019, Doctoral Thesis, §4.5, pp. 86–92) states the corresponding results for $\operatorname{ecl}^K(\mathbb{Z})$ over the subring $\mathbb{Z}$.

## Sources

- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §3, Lemmas 3.2–3.3, Observation 3.4, Proposition 3.5, and Theorem 3.6, pp. 910–911; §4, Corollary 4.1, Fact 4.2, and Theorem 4.3, pp. 911–912.
- G. O. Jones and A. J. Wilkie, "Locally polynomially bounded structures", *Bulletin of the London Mathematical Society* 40(2) (2008), 239–248, doi:10.1112/blms/bdn004 (not read; unverified), read in arXiv:math/0701523v2 (22 January 2007, <https://arxiv.org/abs/math/0701523v2>), whose numbering and page numbers are used: §2, p. 7 (definition of locally polynomially bounded structures, with $\mathbb{R}_{\exp}$ as example); §3, Definition 3.1 and Theorem 3.2, p. 9.
- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.3, Proposition 4.57, pp. 76–77; §4.5, Lemmas 4.79–4.81, Proposition 4.84, Corollary 4.85, Theorem 4.88, and Corollaries 4.89–4.90, pp. 87–92.
