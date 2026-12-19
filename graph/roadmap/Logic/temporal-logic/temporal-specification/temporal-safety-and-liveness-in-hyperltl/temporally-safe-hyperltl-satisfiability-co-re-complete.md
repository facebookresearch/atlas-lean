# Satisfiability of temporally safe HyperLTL is co-r.e.-complete

Whether a temporal safety HyperLTL formula is satisfied by some nonempty set of traces is a co-r.e.-complete problem, so it is undecidable but, unlike general HyperLTL satisfiability, lies at the first level of the arithmetical hierarchy.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem for [temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md), whether a given closed temporal safety HyperLTL formula $\varphi$ is satisfied by some nonempty set of traces, is co-r.e.-complete, that is, complete for the class [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md). Hardness holds already for formulas of the form $\forall\exists^*.\,G(X^*)$: a single universal and some existential trace quantifiers, and a body $G\phi \wedge \phi'$ with $\phi$ built from propositions, Booleans and $X$ and $\phi'$ propositional (Lemma 3.10).

## Depends on

- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

- [Satisfiability of temporally safe HyperLTL is co-recursively enumerable](temporally-safe-hyperltl-satisfiability-is-co-re.md)
- [Non-termination of Turing machines reduces to satisfiability of ∀∃ temporally safe HyperLTL](non-termination-reduces-to-temporally-safe-hyperltl.md)

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1>: Theorem 3.7 of arXiv:2205.15138v1, with Proposition 3.9 (membership) and Lemma 3.10 (hardness), under the nonempty trace-set convention.
