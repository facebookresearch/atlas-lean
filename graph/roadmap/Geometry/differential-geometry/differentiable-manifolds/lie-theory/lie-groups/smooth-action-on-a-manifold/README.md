# Smooth action on a manifold

Let $\mathbb{k}$ be a nontrivially normed field, $I$ and $I'$ models with corners on normed $\mathbb{k}$-spaces $E$ and $E'$ with model spaces $H$ and $H'$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic). Let $G$ be a topological space with an atlas of charts to $H$, $M$ one with an atlas of charts to $H'$, and $(g,x)\mapsto g\cdot x$ an operation of $G$ on $M$, with no algebraic axioms required. The action is $C^n$ when the map $G\times M\to M$, $(g,x)\mapsto g\cdot x$, is $C^n$, where $G\times M$ is modelled on the product model with corners $I\times I'$. The condition does not include that $G$ or $M$ is a $C^n$ manifold.

## Idea

Joint smoothness allows both the acting element and the point it acts on to
vary. Acting by a fixed element is the case where only the point moves.

## Statements

- [Joint regularity of an action](smooth-action-on-a-manifold.md) — the definition.
- [Acting by a fixed element](fixed-element.md)
- [The pointwise action on smooth maps](pointwise-action.md)

## In Mathlib

- [Smoothness for each fixed acting element, without charts on the parameter set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SMul.lean#L91 "ContMDiffConstSMul").

## Sources

- Mathlib, [`ContMDiffSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SMul.lean#L68 "ContMDiffSMul").
