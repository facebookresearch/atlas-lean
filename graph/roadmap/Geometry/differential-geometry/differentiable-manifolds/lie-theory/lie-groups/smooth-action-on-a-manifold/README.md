# Smooth action on a manifold

Let $\mathbb{k}$ be a nontrivially normed field, $I$ and $I'$ models with corners on normed $\mathbb{k}$-spaces $E$ and $E'$ with model spaces $H$ and $H'$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic). Let $G$ be a topological space with an atlas of charts to $H$, $M$ one with an atlas of charts to $H'$, and $(g,x)\mapsto g\cdot x$ an operation of $G$ on $M$, with no algebraic axioms required. The action is $C^n$ when the map $G\times M\to M$, $(g,x)\mapsto g\cdot x$, is $C^n$, where $G\times M$ is modelled on the product model with corners $I\times I'$. The condition does not include that $G$ or $M$ is a $C^n$ manifold.

## Idea

A smooth action is how Lie groups act on manifolds: $GL_n(\mathbb{R})$ acts on $\mathbb{R}^n$ by matrix multiplication, the rotation group acts on the sphere, and every Lie group acts on itself by multiplication. The condition is joint smoothness in the pair $(g,x)$. It makes each map $x\mapsto g\cdot x$ smooth and also each orbit map $g\mapsto g\cdot x$, which is what one uses to study orbits and stabilisers.

## Statements

- [Smooth action on a manifold](smooth-action-on-a-manifold.md) — the definition.

## Sources

- Mathlib, [`ContMDiffSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SMul.lean#L68 "ContMDiffSMul").
