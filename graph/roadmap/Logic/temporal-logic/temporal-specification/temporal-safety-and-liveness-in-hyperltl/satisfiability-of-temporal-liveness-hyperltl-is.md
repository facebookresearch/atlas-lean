# Satisfiability of temporal liveness HyperLTL is Σ¹₁-hard

Unlike temporal safety, restricting HyperLTL bodies to liveness properties does not lower the complexity of satisfiability: it remains $\Sigma^1_1$-hard for formulas with one universal trace quantifier followed by existential ones.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem, whether some nonempty set of traces satisfies a given formula, is $\Sigma^1_1$-hard for $\forall\exists^*$ [temporal liveness HyperLTL formulas](temporal-liveness-hyperltl-formulas.md): every $\Sigma^1_1$ set many-one reduces to the set of satisfiable closed HyperLTL formulas $\forall\pi_1\exists\pi_2 \dots \exists\pi_m.\,\phi$ whose body $\phi$ describes a liveness property. In particular the problem is undecidable and not arithmetical.

With the $\Sigma^1_1$ upper bound for HyperLTL satisfiability (Fortin, Kuijer, Totzke and Zimmermann), the problem is $\Sigma^1_1$-complete, as Table 1 of the source records.

Here $\Sigma^1_1$ is the class of sets of natural numbers definable by an arithmetic formula preceded by a block of existential quantifiers over functions $\mathbb N \to \mathbb N$. [Hardness and completeness](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) use computable many-one reductions on codes of formulas. Unlike the $1$-reductions on the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) page, these reductions need not be injective.

## Depends on

- [Temporal liveness HyperLTL formulas](temporal-liveness-hyperltl-formulas.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Temporally safe HyperLTL with LTL specifications is Σ¹₁-complete](ltl-specifications-make-temporal-safety-sigma-1-1-complete.md)
- [Folding an LTL requirement into a universal trace block](fold-ltl-into-universal-trace-block.md)
- [Satisfiability, validity and model checking of LTL are PSPACE-complete](../../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-linear-tem/ltl-pspace-complete.md)
- [Effective reduction of HyperLTL specifications to liveness](hyperltl-specification-liveness-reduction.md)
- [HyperLTL satisfiability is in Σ¹₁](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-is-in-sigma-1-1.md)
- [The hierarchy is closed under computable precomposition](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1>: Theorem 4.2 of arXiv:2205.15138v1, proved through Theorem 4.3, and Section 1 and Table 1 (the $\Sigma^1_1$ upper bound recalled from Fortin, Kuijer, Totzke and Zimmermann, and completeness for the temporal liveness fragment).
