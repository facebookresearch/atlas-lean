# Satisfiability of LTL specifications with ∀∃*.G HyperLTL formulas lies in Σ¹₁

Atomic propositions are drawn from a fixed countably infinite supply. Consider the instances made of a finite set $\mathrm{AP}$ of atomic propositions and a [specification](ltl-and-hyperltl-specifications.md) $(\psi, \varphi)$ over $\mathrm{AP}$ in which $\psi$ is an LTL formula and $\varphi$ is a HyperLTL formula of the form $\forall\exists^*.\,G$, as on [temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md). Code them as natural numbers by a coding computable in both directions. The set of codes of satisfiable instances is in [$\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md).

## Expansion

A good expansion adds pages for:

- the reduction of satisfiability by a nonempty set of traces to HyperLTL satisfiability, which allows the empty set;
- the $\Sigma^1_1$ bound for HyperLTL satisfiability with $\mathrm{AP}$ part of the input, since [the existing page](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md) fixes $\mathrm{AP}$;
- the closure of $\Sigma^1_1$ under preimages by computable functions.

## Depends on

- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md): the fragment $\forall\exists^*.\,G$.
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Folding an LTL requirement into a universal trace block](fold-ltl-into-universal-trace-block.md)
- [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md): membership, for a fixed $\mathrm{AP}$.
- The reduction from satisfiability by a nonempty set of traces to satisfiability, the $\Sigma^1_1$ bound for HyperLTL satisfiability with $\mathrm{AP}$ part of the input, and the closure of $\Sigma^1_1$ under computable preimages. These are distinct prerequisites with no page here; see `## Expansion`.

## Sources

The membership is derived here. The following credits are for the conventions of this page only:

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): Definition 2.4 (specifications) and the notation of Section 2.3 for the fragment $\forall\exists^*.\,G$.
