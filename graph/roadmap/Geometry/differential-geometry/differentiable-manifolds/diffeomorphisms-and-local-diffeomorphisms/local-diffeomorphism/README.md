# Local diffeomorphism

Let $\mathbb{k}$ be a nontrivially normed field, $M$ a topological space charted with a model with corners $I$, $N$ one charted with a model with corners $J$ (on normed $\mathbb{k}$-vector spaces), and $n\in\mathbb{N}\cup\{\infty,\omega\}$. A map $f:M\to N$ is a $C^n$ local diffeomorphism when every point $x\in M$ has an open neighbourhood $U$ on which $f$ agrees with a bijection $\Phi$ from $U$ onto an open set $V\subseteq N$ such that $\Phi$ is $C^n$ on $U$ and $\Phi^{-1}$ is $C^n$ on $V$. Neither $M$ nor $N$ needs to be a $C^n$ manifold for the definition.

## Idea

A local diffeomorphism looks like a diffeomorphism near each point, but need not be injective or surjective globally. The map $t\mapsto(\cos t,\sin t)$ from $\mathbb{R}$ to the circle is a smooth local diffeomorphism that wraps the line infinitely often around the circle; $z\mapsto z^2$ on $\mathbb{C}\setminus\{0\}$ is another, two-to-one. Local diffeomorphisms are open maps, and a bijective one is a diffeomorphism: the local inverses fit together into a global inverse that is $C^n$. Being a local diffeomorphism at a point depends only on the map near that point, and composing a continuous map with a local diffeomorphism neither creates nor destroys its smoothness.

## Statements

- [Local diffeomorphism of class C^n](local-diffeomorphism-of-class-cn.md) — the definition.
- [Local diffeomorphism at a point](local-diffeomorphism-at-a-point.md) — the pointwise notion.
- [Local diffeomorphisms are open maps](local-diffeomorphisms-are-open-maps.md) — a basic topological consequence.
- [A bijective local diffeomorphism is a diffeomorphism](bijective-local-diffeo-is-a-diffeomorphism.md) — the link with global diffeomorphisms.
- [Local diffeomorphisms only depend on germs](congr-of-eventually-eq.md) — a map that agrees with a local diffeomorphism near a point is one at that point.
- [A local diffeomorphism at a point is Cⁿ near it](eventually-cont-mdiff-at.md) — smoothness on a whole neighbourhood.
- [Smoothness through a local diffeomorphism](cont-mdiff-iff-comp.md) — a continuous map into the source is Cⁿ exactly when its composite with the local diffeomorphism is.
- [Smoothness at a point through a local diffeomorphism](cont-mdiff-at-of-comp.md) — the pointwise form of one direction.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalDiffeomorph.lean#L159 "IsLocalDiffeomorphAt"), where the declarations of this card are stated.
