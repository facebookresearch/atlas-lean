# Tangent space at a point

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$, $H$ a topological space and $I$ a model with corners on $E$ with model space $H$. Let $M$ be a topological space with a charted-space structure modelled on $H$ (an atlas of open partial homeomorphisms from $M$ to $H$, and for each point a chosen chart of the atlas whose domain contains it), and let $x\in M$; $M$ need not be a manifold.

The tangent space $T_xM$ of $M$ at $x$ relative to $I$ is defined to be the model vector space $E$ itself. It carries the topology, the additive group structure and the $\mathbb{k}$-vector space structure of $E$; with them it is a topological additive group with continuous scalar multiplication, and it is normable: its topology is induced by some $\mathbb{k}$-seminorm. The norm of $E$ is not part of this structure.

## Sources

- Mathlib, [`TangentSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L1033 "TangentSpace").
