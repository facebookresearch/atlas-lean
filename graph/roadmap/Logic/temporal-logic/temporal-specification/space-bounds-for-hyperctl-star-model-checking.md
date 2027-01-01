# Space bounds for HyperCTL* model checking by levels of quantifiers

Let $\varphi$ be a [HyperCTL*](hyperctl-star.md) specification, let $h \ge 1$ be the largest [level](buchi-automata-for-hyperctl-star-formulas.md) of the closed formulas in it, written in negation normal form, and let $|K| \ge 2$ be the length of a description of a finite total Kripke structure $K$ that lists its states, transitions and labels. Let $T_0(z) = z$ and $T_{j+1}(z) = 2^{T_j(z)}$, and let $y = |\varphi| \log_2 |K|$.

1. There is a constant $c$ such that $K \models \varphi$ can be decided in deterministic space $c \, y^2$ for $h = 1$, and in deterministic space $T_{h-1}(c \, y)$ for $h \ge 2$.
2. For a fixed $\varphi$ the problem is in [NL](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md) for $h = 1$ and in [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) for $h = 2$. For $h \ge 3$ it can be decided in space $T_{h - 2}(|K|^C)$ with a constant $C$ that depends on $\varphi$.
3. In particular, model checking for [HyperLTL](hyperltl.md) formulas with $m$ alternations in the prefix of quantifiers can be decided in polynomial space for $m = 0$, and in space $T_m(c \, |\varphi| \log_2 |K|)$ for $m \ge 1$.

A HyperLTL formula of alternation depth $0$ in the sense of the page on HyperCTL* has level $1$. The level does not count the operators $\mathbf U$ and $\mathbf R$. For a formula $\exists \pi. \psi$ in which $\psi$ is a formula of linear temporal logic the first statement is the usual bound by polynomial space, whatever the number of temporal operators in $\psi$ is.

## Depends on

- [HyperCTL*](hyperctl-star.md)
- [HyperLTL](hyperltl.md)
- [Büchi automata for HyperCTL* formulas](buchi-automata-for-hyperctl-star-formulas.md)
- [The complexity class NL](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Büchi automata for HyperCTL* formulas](buchi-automata-for-hyperctl-star-formulas.md)
- [Lasso characterization of Büchi nonemptiness](../../../TheoryOfComputation/omega-automata-and-games/emptiness-of-b-chi-automata/language-nonempty-iff-has-lasso.md)
- [Savitch's theorem: NSPACE(s) is contained in DSPACE(s²)](../../../TheoryOfComputation/complexity-classes/containments-between-time-and-space-classes/savitch-nspace-in-dspace-squared.md)
- [Immerman-Szelepcsenyi theorem: NL = coNL](../../../TheoryOfComputation/complexity-classes/immerman-szelepcsenyi.md)

## Expansion

First compare the statement with B. Finkbeiner, M. N. Rabe and C. Sánchez, *Algorithms for Model Checking HyperLTL and HyperCTL\** (CAV 2015) (not read; unverified). A good expansion constructs the [automata for HyperCTL* formulas](buchi-automata-for-hyperctl-star-formulas.md) on the fly. A further expansion adds lower bounds, by a reduction from the satisfiability of quantified propositional temporal logic in prenex form.

## Related topics

- [Satisfiability, validity and model checking of LTL are PSPACE-complete](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-linear-tem/ltl-pspace-complete.md)

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal logics for hyperproperties", *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, extended version arXiv:1401.4492, <https://arxiv.org/abs/1401.4492>, Section 6, Theorem 5 (not read; unverified), for related upper bounds in terms of the alternation depth, which is another measure than the level.
- The same work, Section 6, the remark on efficiency, p. 14 (not read; unverified), for logarithmic space in the size of the system when the quantifiers in front are all of one kind and the body has no quantifier.

The bounds in terms of the level and their proof are derived here.
