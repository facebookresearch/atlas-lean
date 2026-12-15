# Action of a free homotopy on induced homomorphisms of higher homotopy groups

Let $X$ and $Y$ be [topological spaces](../../../../topological-spaces/topological-space.md), let $x_0 \in X$, let $\varphi_t \colon X \to Y$ ($t \in [0,1]$) be a [homotopy](../../homotopy.md) between [continuous maps](../../../../topological-spaces/continuous-map.md) $\varphi_0, \varphi_1 \colon X \to Y$, and let $h \colon [0,1] \to Y$ be the [path](../../paths-and-path-homotopies/path-topological-space.md) $h(t) = \varphi_t(x_0)$ from $\varphi_0(x_0)$ to $\varphi_1(x_0)$. Then for every integer $n \ge 1$, the [induced homomorphisms](../homotopy-group-induced-homomorphism.md) on [homotopy groups](../homotopy-group.md) satisfy

$$
\varphi_{0*} = \beta_h \circ \varphi_{1*} \colon \pi_n(X, x_0) \longrightarrow \pi_n(Y, \varphi_0(x_0)),
$$

where $\beta_h \colon \pi_n(Y, \varphi_1(x_0)) \to \pi_n(Y, \varphi_0(x_0))$ is the [change of basepoint isomorphism](homotopy-group-basepoint-change.md) induced by $h$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Homotopy of continuous maps](../../homotopy.md)
- [Path in a topological space](../../paths-and-path-homotopies/path-topological-space.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../homotopy-group.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](../homotopy-group-induced-homomorphism.md)
- [Change of basepoint isomorphism for higher homotopy groups](homotopy-group-basepoint-change.md)

## Proof depends on

None.

## Expansion

- Prove that $\varphi_{0*} = \beta_h \circ \varphi_{1*}$ on $\pi_n(X, x_0)$ for every integer $n \ge 1$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 342).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, p. 342; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.
