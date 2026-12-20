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

## Expansion

For the universal fragment, the trace-dependence predicate restricts each output to its designated input history. The split-input reduction encodes LTL synthesis for two processes, one observing only $a$ and producing $c$, the other observing only $b$ and producing $d$. The remaining prerequisite is the undecidability of distributed LTL synthesis for architectures with information forks (Finkbeiner and Schewe, LICS 2005), together with its application to this split-input architecture.

For $\forall^1\exists^1$ realizability, the Post correspondence problem supplies the undecidable starting problem. Theorem 5 of the CAV 2018 paper points to the [HyperLTL satisfiability construction](satisfiability-of-forall-exists-hyperltl.md) for the idea that the existential trace checks the next step of a candidate solution. The missing step is the effective construction of a $\forall^1\exists^1$ formula from a PCP instance and the proof that a strategy realizes it exactly when that instance has a solution. The CAV 2020 proof of Theorem 4 recalls the HyperLTL result but gives its PCP reduction for a different HyperQPTL prefix.

## Sources

- Bernd Finkbeiner, Christopher Hahn, Philip Lukert, Marvin Stenger and Leander Tentrup, "Synthesizing reactive systems from hyperproperties", in *Computer Aided Verification (CAV 2018)*, Lecture Notes in Computer Science 10981, 289–306, Springer, 2018, doi:[10.1007/978-3-319-96145-3_16](https://doi.org/10.1007/978-3-319-96145-3_16). Numbering of the version read, arXiv:1905.13511v1: Definition 1, Table 1, Corollary 1 and Theorems 2–5 in Section 3, with the sentence before Theorem 5 for the $\forall^1\exists^1$ case.
- B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, "Realizing ω-regular hyperproperties", in *Computer Aided Verification (CAV 2020)*, Lecture Notes in Computer Science 12225, Springer, 2020, pp. 40–63, doi:10.1007/978-3-030-53291-8_4; read as arXiv:2101.07161v1, <https://arxiv.org/abs/2101.07161v1>: the proof of Theorem 4 in Section 4, which states that realizability of HyperLTL formulas with a $\forall\pi$ quantifier followed by an $\exists\pi$ quantifier is undecidable.
