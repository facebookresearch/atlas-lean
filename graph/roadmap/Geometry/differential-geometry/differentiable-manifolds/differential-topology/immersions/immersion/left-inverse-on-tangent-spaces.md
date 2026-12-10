# The differential of an immersion has a left inverse

Let $K$ be a nontrivially normed field. Let $M$ and $N$ be charted topological spaces with models with corners in normed $K$-vector spaces. Let $f:M\to N$ be a $C^n$ immersion, where $n$ is a positive integer, $\infty$ or $\omega$. Thus in extended charts of the maximal $C^n$ atlases around each point and its image, $f$ is a coordinate inclusion $u\mapsto (u,0)$ up to a continuous linear isomorphism of the target model. The source chart domain maps into the target chart domain, and the normed space of complementary coordinates is fixed for all source points.

For every $x\in M$, the manifold differential $df_x:T_xM\to T_{f(x)}N$ has a continuous $K$-linear left inverse: there is a map $L:T_{f(x)}N\to T_xM$ of this kind with $L\circ df_x$ the identity on $T_xM$.

Source: Mathlib, [`Manifold.IsImmersion.isDiffImmersionAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Immersion.lean#L1007 "Manifold.IsImmersion.isDiffImmersionAt").
