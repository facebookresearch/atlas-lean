# A Lie group is a topological group

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic). Let $G$ be a Lie group of class $C^n$ modelled on $I$, that is, a group $G$ with a topology and an atlas of charts to $H$ such that $G$ is a $C^n$ manifold modelled on $I$, multiplication $G\times G\to G$ is $C^n$ (with $G\times G$ modelled on the product model with corners $I\times I$), and inversion $G\to G$ is $C^n$.

Then $G$, with its topology, is a topological group: multiplication $G\times G\to G$ (for the product topology) and inversion $G\to G$ are continuous.

## Sources

- Mathlib, [`topologicalGroup_of_lieGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/LieGroup.lean#L133 "topologicalGroup_of_lieGroup").
