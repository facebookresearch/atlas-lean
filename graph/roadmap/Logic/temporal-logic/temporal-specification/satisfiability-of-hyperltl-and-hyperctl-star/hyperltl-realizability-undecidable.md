# Realizability of ∀∃ HyperLTL is undecidable

No algorithm decides whether a HyperLTL formula over inputs and outputs is realized by some strategy, already for formulas whose quantifier prefix is one universal followed by one existential trace quantifier; synthesis is also undecidable for the purely universal fragment.

**Setting.** For atomic propositions $\mathrm{AP} = I \cup O$ split into inputs and outputs, a *strategy* $f\colon (2^I)^* \to 2^O$ produces one trace for every infinite input sequence, and a [HyperLTL](../hyperltl.md) formula $\varphi$ is *realizable* if some strategy's set of traces satisfies $\varphi$, as for [HyperQPTL realizability](../hyperqptl/realizability-of-hyperqptl-formulas.md). The *synthesis* problem asks to decide realizability (and construct a strategy). $\forall^*$ is the fragment whose trace quantifier prefix is purely universal, and $\forall^*\exists^*$ the fragment whose prefix is a block of universal quantifiers followed by a block of existential ones.

**Theorem (Finkbeiner, Hahn, Lukert, Stenger and Tentrup).** Realizability of $\forall^*\exists^*$ HyperLTL is undecidable, already for formulas with one universal and one existential trace quantifier ($\forall^1\exists^1$) (Theorem 5 of the source and the sentence before it, in Section 3; the proof of Theorem 4 of Finkbeiner, Hahn, Hofmann and Tentrup states the $\forall\exists$ case as established).

The source also shows that the synthesis problem for universal HyperLTL, the $\forall^*$ fragment, is undecidable (Theorem 2).

Both results are in Section 3 of the source. By contrast, realizability is PSPACE-complete for the $\exists^*$ fragment (Corollary 1), decidable for $\exists^*\forall^1$ (Theorem 4) and for the linear $\forall^*$ fragment (Theorem 3), undecidable for $\exists^*\forall^{>1}$, and the $\forall^1$ case is LTL realizability.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Realizability of HyperQPTL formulas](../hyperqptl/realizability-of-hyperqptl-formulas.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [The HyperLTL trace-dependence predicate](hyperltl-trace-dependence.md)
- [Encoding split-input LTL synthesis in universal HyperLTL](split-input-synthesis-to-hyperltl.md)
- [Distributed synthesis for CTL and LTL specifications is undecidable for architecture A₀](../lower-bounds-for-hyperltl-and-hyperctl-star/distributed-synthesis-for-a0-is-undecidable.md)
- [Translating LTL from the root convention of A₀ to split-input traces](a0-to-split-input-ltl.md)
- [Successive input branches in the HyperLTL domino encoding](hyperltl-domino-branches.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

For $\forall^1\exists^1$ realizability, the proof of Theorem 5 (CAV 2018) refers to the [HyperLTL satisfiability construction](satisfiability-of-forall-exists-hyperltl.md). The extended article (*Acta Informatica*, Section 4.5, Theorem 10) describes how to encode the Post correspondence problem (PCP) in a strategy tree. The branch on which the single input is always true carries the proposed solution. Removing a domino shifts the top and bottom words by the lengths of its two sides. On the successor branch the input becomes permanently true one step later.

The remaining step is an effective construction of a closed $\forall\pi\,\exists\pi'$ sentence and a proof that a strategy realizes it exactly when a nonempty sequence of dominoes solves the instance. Specify the scope of the solution test (the display for $\varphi_{\mathrm{reduc}}$ on p. 14 places $\varphi_{\mathrm{sol}}(\pi)$ before the binder for $\pi$), the letter comparisons at the two offsets, and the successor condition once only padding remains. Account for empty domino words or establish undecidability for the restriction used. Both directions must use outputs determined by strictly earlier inputs, including at positions shared by several branches.

## Sources

- Bernd Finkbeiner, Christopher Hahn, Philip Lukert, Marvin Stenger and Leander Tentrup, "Synthesizing reactive systems from hyperproperties", in *Computer Aided Verification (CAV 2018)*, Lecture Notes in Computer Science 10981, 289–306, Springer, 2018, doi:[10.1007/978-3-319-96145-3_16](https://doi.org/10.1007/978-3-319-96145-3_16). Numbering of the version read, arXiv:1905.13511v1: Definition 1, Table 1, Corollary 1 and Theorems 2–5 in Section 3, with the sentence before Theorem 5 for the $\forall^1\exists^1$ case.
- B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, "Realizing ω-regular hyperproperties", in *Computer Aided Verification (CAV 2020)*, Lecture Notes in Computer Science 12225, Springer, 2020, pp. 40–63, doi:10.1007/978-3-030-53291-8_4; read as arXiv:2101.07161v1, <https://arxiv.org/abs/2101.07161v1>: the proof of Theorem 4 in Section 4, which states that realizability of HyperLTL formulas with a $\forall\pi$ quantifier followed by an $\exists\pi$ quantifier is undecidable.
- B. Finkbeiner, C. Hahn, P. Lukert, M. Stenger and L. Tentrup, “Synthesizing Reactive Systems from Hyperproperties”, CAV 2018, doi:10.1007/978-3-319-96145-3_16, [arXiv:1905.13511v1](https://arxiv.org/abs/1905.13511v1), Section 3, Figure 1(a) and proof of Theorem 2, p. 6 (split inputs), and proof of Theorem 5, p. 9 (reference to the satisfiability argument).
- B. Finkbeiner and S. Schewe, “Uniform Distributed Synthesis”, LICS 2005, doi:10.1109/LICS.2005.53, [authors' PDF](https://finkbeiner.groups.cispa.de/_assets/paper.BUE6QkoK.pdf), Figure 1(a), Section 2, pp. 2–3 (root direction and computation tree), and Section 5, Lemma 5.1 and its proof, p. 9 (undecidability for $A_0$).
- B. Finkbeiner, C. Hahn, P. Lukert, M. Stenger and L. Tentrup, “Synthesis from Hyperproperties”, *Acta Informatica*, [December 2019](https://finkbeiner.groups.cispa.de/publications/2019-synthesis-from-hyperproperties/), doi:10.1007/s00236-019-00358-2, [authors' manuscript](https://finkbeiner.groups.cispa.de/_assets/paper.HAp3hHUA.pdf), Section 2, p. 5 (strategy traces), and Section 4.5, Theorem 10 and its proof, pp. 13–15 (branch selection, solution test and domino removal).
