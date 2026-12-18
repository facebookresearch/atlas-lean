# Module checking for the fully enriched μ-calculus is undecidable

Checking a finite module against a formula of the μ-calculus with inverse programs, graded modalities and nominals, in the memoryless setting where the environment always makes the same choice at duplicate nodes, is undecidable.

**Theorem (Ferrante, Murano and Parente).** Formulas of the *fully enriched μ-calculus* are built, in positive normal form, from $\mathit{true}$, $\mathit{false}$, atomic propositions $p, \neg p$, nominals $o, \neg o$ and variables $y$ by $\vee$, $\wedge$, the graded modalities $\langle n, \alpha\rangle\varphi$ ("$\varphi$ holds in at least $n + 1$ $\alpha$-successors") and $[n, \alpha]\varphi$ ("$\varphi$ holds in all but at most $n$ $\alpha$-successors"), and the fixpoints $\mu y.\varphi$ and $\nu y.\varphi$, where $\alpha$ ranges over atomic programs $a$ and their inverses $a^-$ (with $R(a^-) = R(a)^{-1}$) and $n \ge 0$ is written in binary; nominals are interpreted as singleton sets of initial states. A *module* $\mathcal M = \langle W_s, W_e, W_0, R, L\rangle$ is a finite Kripke structure over the atomic programs with states split into system states $W_s$ and environment states $W_e$ (see [module checking](module-checking.md)). In the *memoryless* module checking problem, $\mathcal M \models_r \varphi$ holds iff for every Kripke structure obtained from the acyclic unwinding (computation graph) of $\mathcal M$ by disabling, at each environment node, some but not all of its outgoing transitions, the same choice being made at duplicate environment nodes, there is an initial node at which $\varphi$ holds (Sections 3 and 7 of the source: a sentence holds "at a root node"). There is no algorithm that decides, given a finite module $\mathcal M$ and a fully enriched μ-calculus sentence $\varphi$, whether $\mathcal M \models_r \varphi$. The proof (Section 7 of the source) reduces from Berger's tiling problem.

By contrast, module checking finite-state and pushdown systems against the hybrid graded μ-calculus, which has no inverse programs, is decidable: EXPTIME-complete for finite-state modules, and 2EXPTIME-complete in the formula and EXPTIME-complete in the system for pushdown modules (Theorems 2 and 3 of the source).

## Depends on

- [Module checking](module-checking.md)
- [Formulas of the modal μ-calculus](../../modal-logic/modal-calculus/mu-formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Tiling reduces to memoryless module checking for the fully enriched μ-calculus](tiling-reduces-to-memoryless-module-checking-for-the-fully-enriched-mu-calculus.md)
- [Quadrant tiling is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)

## Sources

- A. Ferrante, A. Murano and M. Parente, "Enriched MU-Calculi Module Checking", *Logical Methods in Computer Science* 4(3), 2008, paper 1, <https://doi.org/10.2168/LMCS-4(3:1)2008>; numbers from arXiv:0805.3462v2, <https://arxiv.org/abs/0805.3462v2>: Section 2.2 (hybrid graded μ-calculus), Section 3 (modules), Section 7: Theorem 4 and its proof, Theorems 2 and 3.
- P. A. Bonatti and A. Peron, "On the undecidability of logics with converse, nominals, recursion and counting", *Artificial Intelligence* 158(1):75–96, 2004, <https://doi.org/10.1016/j.artint.2004.04.012>: the formula $\varphi$ and the undecidability of satisfiability of the fully enriched μ-calculus; not read directly here: this clause rests on its statement in the arXiv copy of the first source above (proof of Theorem 4).
