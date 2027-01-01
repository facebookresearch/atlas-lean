# Dam's translation of CTL* into the modal μ-calculus

Every formula of the branching-time logic CTL star is equivalent to a modal mu-calculus formula of alternation depth at most two, obtained effectively with at most a doubly exponential increase in size.

**Theorem (Dam, 1994).** Interpret $\mathrm{CTL}^*$ and the modal $\mu$-calculus over Kripke structures with total transition relations. For every $\mathrm{CTL}^*$ state formula $\varphi$ there is a modal $\mu$-calculus formula $\varphi^\mu$ of alternation depth at most two such that for every Kripke structure $M$ and state $s$, $M, s \models \varphi$ if and only if $M, s \models \varphi^\mu$. The formula $\varphi^\mu$ is computable from $\varphi$, and its size is at most doubly exponential in the size of $\varphi$. The same holds for $\mathrm{ECTL}^*$, in which path formulas are given by Büchi automata.

## Expansion

Dam translates each path formula under a path quantifier through a tableau (equivalently, a nondeterministic Büchi automaton of exponential size) for the path formula, and expresses the existence of an accepting path through the structure by a system of fixed-point equations: least fixed points for eventualities and greatest fixed points for the recurring acceptance, nested at most once, which gives alternation depth two. Universal path quantifiers are handled by duality. The exponential tableau, combined with the unfolding of the equation system into a single formula, yields the doubly exponential size bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Tableaux and Büchi automata for linear-time path formulas
- Translating Büchi acceptance on paths into nested least and greatest fixed points
- Alternation depth of modal mu-calculus formulas

## Depends on

- [Formulas of the modal μ-calculus](mu-formula.md)
- [State formulas of CTL$^{\ast}$](../../temporal-logic/ctl/ctl-state-and-path-formulas/state-formula.md)
- [Satisfaction of CTL$^{\ast}$ state formulas](../../temporal-logic/ctl/ctl-state-and-path-formulas/state-sat.md)

## Proof depends on

- [Every LTL formula has a finite-state Büchi automaton](../../temporal-logic/model-checking-and-infinite-state-verification/model-checking-for-linear-temporal-logic/exists-buchi.md)

## Sources

- M. Dam, "CTL* and ECTL* as fragments of the modal μ-calculus", Theoretical Computer Science 126(1) (1994), 77–96, [doi:10.1016/0304-3975(94)90269-0](https://doi.org/10.1016/0304-3975%2894%2990269-0) (main translation theorem).
