# Temporally safe HyperLTL with LTL specifications is Σ¹₁-complete

Once an arbitrary LTL property that every trace must satisfy is added, satisfiability of temporal safety HyperLTL jumps to $\Sigma^1_1$-complete, already for one universal trace quantifier followed by existential ones and a single globally operator.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** Atomic propositions are drawn from a fixed countably infinite supply. An instance is a finite set $\mathrm{AP}$ of atomic propositions together with a [specification](ltl-and-hyperltl-specifications.md) $(\psi, \varphi)$ over $\mathrm{AP}$, where $\psi$ is any LTL formula and $\varphi$ is a HyperLTL formula of the form $\forall\exists^*.\,G$. Instances are coded as natural numbers by a coding computable in both directions. The satisfiability problem for these instances is [$\Sigma^1_1$-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): the set of satisfiable instances is in $\Sigma^1_1$, and every $\Sigma^1_1$ set many-one reduces to it by a computable function.

Here $\varphi = \forall\pi_1\exists\pi_2 \dots \exists\pi_m.\,(G\phi) \wedge \phi'$ with $\phi$ and $\phi'$ free of temporal operators, so $\varphi$ is [temporal safety](temporal-safety-hyperltl-formulas.md). The problem asks for a nonempty set of traces, all satisfying $\psi$, that satisfies $\varphi$.

## Remarks

The source's claims beyond the statement above.

- *Safety specifications.* If $\psi$ is itself a safety property, the problem stays within the co-r.e. bound of [the temporal safety case](satisfiability-of-temporally-safe-hyperltl-is.md) (Section 3.3, pp. 6–7, before Theorem 3.11).

## Depends on

- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Satisfiability of LTL specifications with ∀∃*.G HyperLTL formulas lies in Σ¹₁](specification-satisfiability-is-in-sigma-1-1.md): membership.
- [Recurrence reflection and analytic hardness for the saturated instruction set](recurrence-reflection-and-analytic-hardness-for-the-saturated-instruction-set.md): hardness of the machine problem.
- [Recurring two-counter computations reduce to single-globally specifications](recurring-machines-to-single-globally.md): the reduction from machines to specifications.
- [Many-one reducibility is transitive](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md): composing the reductions.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0):
  - Section 3.3, pp. 6–7: the remark on safety specifications, Theorem 3.11 and its proof sketch.
  - Appendix A, p. 16: the full proof of Theorem 3.11.
  - Conventions: the source fixes $\mathrm{AP}$ in its preliminaries (Section 2, p. 3) and chooses it for each machine in the proof of Theorem 3.11 (Appendix A, p. 16), so this page makes $\mathrm{AP}$ part of the instance.
