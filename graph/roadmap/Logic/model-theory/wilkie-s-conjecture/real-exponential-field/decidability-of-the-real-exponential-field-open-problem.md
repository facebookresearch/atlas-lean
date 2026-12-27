# Decidability of the real exponential field (open problem)

Is the complete first-order theory $T_{\exp} = \operatorname{Th}(\mathbb{R}, +, -, \cdot, 0, 1, <, \exp)$ of the real exponential field in the language $\mathcal{L}_{\exp}$ decidable? That is, does there exist a total computable decision procedure that determines, for every first-order $\mathcal{L}_{\exp}$-sentence $\sigma$, whether $\mathbb{R}_{\exp} \models \sigma$?

This question (Tarski's exponential function problem) is closely linked to two further open questions recorded across this topic:

- **Transfer Conjecture for $\mathrm{EXP}$-fields:** Is every o-minimal $\mathrm{EXP}$-field elementarily equivalent to $\mathbb{R}_{\exp}$ (equivalently, is the deductive closure of the computable axiom set $T_{\mathrm{dc}}$ complete)? By [Characterizations of models of real exponentiation and the Transfer Conjecture](transfer-conjecture-equivalences-and-decidability.md), conditionally on a positive answer, $T_{\mathrm{dc}}$ recursively axiomatizes $T_{\exp}$ and hence $T_{\exp}$ is decidable; unconditionally, $T_{\mathrm{dc}}$ is only a computable axiom set and gives no decision procedure for $T_{\exp}$.
- **Real Schanuel conjecture ($\mathrm{SC}_{\mathbb{R}}$):** Does $\mathbb{R}_{\exp}$ have the Schanuel property? By [Embedding exponential algebraic closures and the prime model of real exponentiation](embedding-prime-model-of-real-exponentiation.md), assuming $\mathrm{SC}_{\mathbb{R}}$, the prime model of $T_{\exp}$ embeds (not necessarily elementarily) into every o-minimal $\mathrm{EXP}$-field; by [Transfer of the Schanuel property along universal theories of o-minimal EXP-fields](transfer-of-schanuel-property-along-universal-theory.md), $\mathrm{SC}_{\mathbb{R}}$ holds if and only if every ordered exponential field modeling $T_{\exp}^\forall$ has the Schanuel property.

By [Reduction of quantifier-free, existential, and universal formulas to exponential polynomials](reduction-of-existential-and-universal-exp-theories.md), axiomatizing $T_{\exp}^\exists$ or $T_{\exp}^\forall$ over $T_{\mathrm{rcf}}$ reduces to single depth-$1$ exponential polynomial equations $p(\bar{x}) = 0$ or strict inequalities $p(\bar{x}) > 0$ with $p \in \mathbb{Z}[\bar{x}]_{\exp}$.

This page records the open research question and asserts neither a decision procedure nor undecidability.

## What would settle it

Fix the first-order language $\mathcal{L}_{\exp} = \{+, -, \cdot, 0, 1, <, \exp\}$ and its standard semantics in $\mathbb{R}_{\exp}$. Construct a total computable decider whose output agrees with truth in $\mathbb{R}_{\exp}$ for every $\mathcal{L}_{\exp}$-sentence (equivalently, give an unconditional recursive axiomatization of $T_{\exp}$), or prove undecidability by reduction. A decision procedure or axiomatization conditional on Schanuel's conjecture, on a weak form of Schanuel's conjecture, or on the Transfer Conjecture does not settle the unconditional question.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)
- [Schanuel predimension, the Schanuel property, and essential counterexamples](schanuel-predimension-and-schanuel-property.md)

## Proof depends on

None.

## Status

The following sources were read on 18 December 2026; this page does not certify any later status.

- Krapp (2019, Doctoral Thesis, §1, pp. 1–2; §4.2, pp. 70–74; §4.3, pp. 74–76; Chapter 9, Proposition 9.3, p. 212), Krapp (2019, *J. Log. Anal.* 11:1, §3, p. 9), and Krapp (2024, *Bull. Lond. Math. Soc.* 56(3), §1, pp. 907–908) record that Tarski (1951 (not read; unverified)) posed the decidability of $T_{\exp}$ as an open question and that it remains open unconditionally. They record that Wilkie (1996 (not read; unverified)) proved model completeness and o-minimality of $\mathbb{R}_{\exp}$; that Macintyre and Wilkie (1996 (not read; unverified)) proved conditionally that $T_{\exp}$ is decidable assuming the real Schanuel conjecture and that the decidability of $T_{\exp}$ is equivalent to their Weak Schanuel Conjecture (Krapp 2019, *J. Log. Anal.* 11:1, §3, p. 9; distinct from Kirby's unconditional relative predimension inequality on [Exponential algebraic closure as a pregeometry and essential counterexamples to the Schanuel property](exponential-algebraicity-pregeometry-and-schanuel-counterexamples.md)), reducing decidability of $T_{\exp}$ via a computable axiom set $T_{\mathrm{unres}} \subseteq T_{\exp}$ to decidability of $T_{\exp}^\exists$ (Krapp 2019, Doctoral Thesis, Theorem 4.46, p. 71) and, as adapted by Krapp (Proposition 4.51, p. 73), to decidability of $T_{\exp}^\forall$; and that Berarducci and Servi (2004 (not read; unverified)) showed that the Transfer Conjecture implies decidability of $T_{\exp}$. All known decidability results for the full theory $T_{\exp}$ remain conditional.
- In an unrefereed preprint, Berarducci and Gallinaro (arXiv:2603.08365v3, 25 September 2026, abstract and §1, pp. 1–3; unrefereed preprint, cited for status context only) claim a proof, assuming the real Schanuel conjecture, that $T_{\exp}$ is axiomatized by the theory of definably complete exponential fields satisfying $\exp' = \exp$ (via an unconditional model-completeness result for a corresponding axiom system for the exponential function restricted to $(-1, 1)$); the paper proves this only under the real Schanuel conjecture and gives no unconditional answer to the decidability of $T_{\exp}$.

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §1, pp. 1–2; §4.2, Theorem 4.46 and Proposition 4.51, pp. 70–74; §4.3, pp. 74–76; Chapter 9, Proposition 9.3, p. 212.
- L. S. Krapp, "Value Groups and Residue Fields of Models of Real Exponentiation", *Journal of Logic and Analysis* 11:1 (2019), 1–23, doi:10.4115/jla.2019.11.1 (<https://kops.uni-konstanz.de/handle/123456789/54697>, direct PDF <https://kops.uni-konstanz.de/server/api/core/bitstreams/89b7c4e7-8f76-4853-a9aa-3e51be06c279/content>): §3, Conjecture 3.5, p. 9.
- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §1, Question 1.1, pp. 907–908.
- A. Berarducci and F. Gallinaro, "On the elementary theory of the real exponential field", arXiv:2603.08365v3 (25 September 2026; unrefereed preprint, cited for status context only), <https://arxiv.org/abs/2603.08365v3>: abstract and §1, pp. 1–3.
