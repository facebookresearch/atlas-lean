# Satisfiability of temporal liveness HyperLTL is Σ¹₁-hard

Unlike temporal safety, restricting HyperLTL bodies to liveness properties does not lower the complexity of satisfiability: it remains $\Sigma^1_1$-hard for formulas with one universal trace quantifier followed by existential ones.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem, whether some nonempty set of traces satisfies a given formula, is $\Sigma^1_1$-hard for $\forall\exists^*$ [temporal liveness HyperLTL formulas](temporal-liveness-hyperltl-formulas.md): every $\Sigma^1_1$ set many-one reduces to the set of satisfiable closed HyperLTL formulas $\forall\pi_1\exists\pi_2 \dots \exists\pi_m.\,\phi$ whose body $\phi$ describes a liveness property. In particular the problem is undecidable and not arithmetical.

With the $\Sigma^1_1$ upper bound for HyperLTL satisfiability (Fortin, Kuijer, Totzke and Zimmermann), the problem is $\Sigma^1_1$-complete, as Table 1 of the source records.

Here $\Sigma^1_1$ is the class of sets of natural numbers definable by an arithmetic formula preceded by a block of existential quantifiers over functions $\mathbb N \to \mathbb N$, as on the page [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md), and a problem is $\Sigma^1_1$-hard if every $\Sigma^1_1$ set many-one reduces to it by a computable function.

## Depends on

- [Temporal liveness HyperLTL formulas](temporal-liveness-hyperltl-formulas.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md)

## Proof depends on


- [Temporally safe HyperLTL with LTL specifications is Σ¹₁-complete](temporally-safe-hyperltl-with-ltl-specifications.md)
- [Effective reduction of HyperLTL specifications to liveness](hyperltl-specification-liveness-reduction.md)
- [Folding an LTL requirement into a universal trace block](fold-ltl-into-universal-trace-block.md)

## Expansion

Theorem 4.3 preserves the quantifier prefix by testing each original body at the last occurrence of a fresh marker. For a nonempty universal block, a nonempty class of traces with the same last-marker time is closed under the required existential witnesses: they must share that time with the universal traces. Taking suffixes from that time recovers a model of the original specification. This uses the pointwise synchronization condition rather than an existence claim for inclusion-minimal models.

Theorem 3.11 supplies hardness for specifications with a single universal trace quantifier. Folding the trace requirement into that quantifier's body gives hardness for unrestricted $\forall\exists^*$ HyperLTL satisfiability. On inputs with an LTL-satisfiable folded body, the uniform last-marker transformation gives an equisatisfiable temporal liveness formula without a separate trace requirement. The explicit many-one composition still needs to account for an LTL-unsatisfiable folded body: such an input is a no-instance, whereas Theorem 4.3 assumes a satisfiable body.

A general definition of the analytical hierarchy, including the levels $\Sigma^1_n$ and $\Pi^1_n$ and completeness under computable many-one reductions, remains a separate prerequisite. Section 2.4 gives the first-level quantifier descriptions, not that general definition.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1>: Theorem 4.2 of arXiv:2205.15138v1, proved through Theorem 4.3, and Section 1 and Table 1 (the $\Sigma^1_1$ upper bound recalled from Fortin, Kuijer, Totzke and Zimmermann, and completeness for the temporal liveness fragment).
