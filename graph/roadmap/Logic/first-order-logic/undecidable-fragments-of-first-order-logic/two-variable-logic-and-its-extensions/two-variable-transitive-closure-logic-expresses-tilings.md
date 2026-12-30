# Two-variable logic with transitive closure expresses tilings of the quadrant

For a formula $\varphi(x,y)$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md) with the free variables $x,y$ let $[\mathrm{TC}\,\varphi](x,y)$ hold in a structure if $y$ is reached from $x$ by a finite sequence of steps $u\to v$ with $\varphi(u,v)$, and let $[\mathrm{DTC}\,\varphi](x,y)$ hold if $y$ is reached from $x$ by a finite sequence of steps $u\to v$ with $\varphi(u,v)$ in which $v$ is the only element $w$ with $\varphi(u,w)$. The logics $\mathrm{FO}^2(\mathrm{TC})$ and $\mathrm{FO}^2(\mathrm{DTC})$ extend two-variable logic by these formulas.

There is an algorithm that computes, from an instance of the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md), a sentence $\theta$ of $\mathrm{FO}^2(\mathrm{DTC})$ and a sentence $\tau$ of $\mathrm{FO}^2(\mathrm{TC})$, both over unary and two binary relation symbols and with closures of formulas without quantifiers only, such that the following are equivalent:

1. the instance has a tiling of $\mathbb N\times\mathbb N$;
2. $\theta$ is satisfiable;
3. $\tau$ is satisfiable.

It does not matter whether the empty sequence of steps is allowed: in both sentences the closures are applied only to pairs of different elements.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Formulas of first-order logic with transitive closure](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/transitive-closure-logic-and-nl/tcfo.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Expansion

Compare the sentences with those of Grädel, Otto and Rosen, and find the locator of their theorem. The proof marks the elements by the parities of two coordinates, so that a closure composes exactly two steps.

## Sources

- E. Grädel, M. Otto and E. Rosen, "Undecidability results on two-variable logics", *Archive for Mathematical Logic* 38(4–5):313–354, 1999, doi:10.1007/s001530050130 (not read; unverified), for the undecidability that the sentences prove.
- The sentences and the equivalence are derived here.
