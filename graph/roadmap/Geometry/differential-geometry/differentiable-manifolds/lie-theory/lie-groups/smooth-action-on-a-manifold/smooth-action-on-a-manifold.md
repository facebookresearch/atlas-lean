# Joint regularity of an action

Let $\mathbb{k}$ be a nontrivially normed field, $I$ a model with corners on a normed space $E$ over $\mathbb{k}$ with model space $H$, $I'$ a model with corners on a normed space $E'$ over $\mathbb{k}$ with model space $H'$, and $n$ a smoothness exponent (a natural number, $\infty$, or $\omega$, analytic). Let $G$ be a topological space with an atlas of charts to $H$, $M$ a topological space with an atlas of charts to $H'$, and $G\times M\to M$, $(g,x)\mapsto g\cdot x$, an operation of $G$ on $M$ (no algebraic axioms are required).

The action is $C^n$ when the map $G\times M\to M$, $(g,x)\mapsto g\cdot x$, is $C^n$, where $G\times M$ is modelled on the product model with corners $I\times I'$. The condition does not include that $G$ or $M$ is a $C^n$ manifold.

## Sources

- Mathlib, [`ContMDiffSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SMul.lean#L68 "ContMDiffSMul").
