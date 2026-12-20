# Temporally safe HyperLTL with LTL specifications is Σ¹₁-complete

Once an arbitrary LTL property that every trace must satisfy is added, satisfiability of temporal safety HyperLTL jumps to $\Sigma^1_1$-complete, already for one universal trace quantifier followed by existential ones and a single globally operator.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem for [specifications](ltl-and-hyperltl-specifications.md) $(\psi, \varphi)$, with $\psi$ an arbitrary LTL formula and $\varphi$ a HyperLTL formula of the form $\forall\exists^*.\,G$, is $\Sigma^1_1$-complete: the set of such satisfiable specifications is in $\Sigma^1_1$ and every $\Sigma^1_1$ set many-one reduces to it. Here $\varphi = \forall\pi_1\exists\pi_2 \dots \exists\pi_m.\,(G\phi) \wedge \phi'$ with $\phi$ and $\phi'$ free of temporal operators, so $\varphi$ is temporal safety; the problem asks for a nonempty set of traces all satisfying $\psi$ that satisfies $\varphi$.

If $\psi$ is itself a safety property, it can be merged into $\varphi$ and the problem stays co-r.e.; the jump comes from non-safety LTL specifications.

Here $\Sigma^1_1$ is the class of sets of natural numbers definable by an arithmetic formula preceded by a block of existential quantifiers over functions $\mathbb N \to \mathbb N$, as on the page [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md), and a problem is $\Sigma^1_1$-hard if every $\Sigma^1_1$ set many-one reduces to it by a computable function.

## Depends on

- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-is-sigma-1-1-complete.md)

## Proof depends on


- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/computability/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Recurring two-counter computations reduce to single-globally specifications](recurring-machines-to-single-globally.md)

## Expansion

For membership in $\Sigma^1_1$, conjoin the LTL condition $\psi$ to the HyperLTL matrix with each atom of $\psi$ indexed by the universally quantified trace variable. The resulting formula has the same nonempty models as the specification, so the existing unrestricted HyperLTL satisfiability bound applies. If $\psi$ is a safety property, this conjunction preserves temporal safety and the existing co-r.e. bound applies.

For hardness, the [recurring-machine reduction](recurring-machines-to-single-globally.md) uses [two disjoint configuration encodings](counter-configuration-trace-encoding.md), with counter values given by unique marker positions. The [LTL check](ltl-checks-counter-transitions.md) verifies the machine step and requires the countdown to decrease unless the first instruction is $\ell_1$. The [HyperLTL condition](hyperltl-stitches-configuration-pairs.md) requires a starting configuration and matches each second component to a first component using one $G$. The reduction combines with the existing hardness of recurring computations.

The remaining background prerequisite is a definition of the analytical hierarchy at arbitrary levels $\Sigma^1_n$ and $\Pi^1_n$, including hardness and completeness under computable many-one reductions. Section 2.4 gives the first-level quantifier characterizations rather than those general definitions.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1>: Theorem 3.11 of arXiv:2205.15138v1 and its proof sketch (full proof in Appendix A).
