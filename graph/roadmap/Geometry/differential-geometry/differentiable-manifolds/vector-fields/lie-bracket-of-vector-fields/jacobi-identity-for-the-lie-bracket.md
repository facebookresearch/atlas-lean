# Jacobi identity for the Lie bracket

Let $\mathbb{K}$ be a nontrivially normed field and $E$ a complete normed space over $\mathbb{K}$. Call $\mathbb{K}$ real or complex when it is isomorphic to $\mathbb{R}$ or to $\mathbb{C}$ by a field isomorphism that preserves the norm. Let $I$ be a model with corners on $E$ and $M$ a manifold modelled on $I$, of class $C^3$ if $\mathbb{K}$ is real or complex and analytic ($C^\omega$) otherwise. Let $U,V,W$ be vector fields on $M$ which, as maps $x\mapsto(x,U(x))$ from $M$ to the tangent bundle $TM$, are $C^2$ if $\mathbb{K}$ is real or complex and analytic otherwise. Then

$$
[U,[V,W]]=[[U,V],W]+[V,[U,W]]
$$

as vector fields on $M$.

## Sources

- Mathlib, [`VectorField.leibniz_identity_mlieBracket`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/LieBracket.lean#L1152 "VectorField.leibniz_identity_mlieBracket").
