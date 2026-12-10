# A homotopy equivalence f: X → Y induces isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for every n and every basepoint

Let $f\colon X \to Y$ be a homotopy equivalence of topological spaces: there is a continuous $g\colon Y \to X$ with $g \circ f$ homotopic to $\mathrm{id}_X$ and $f \circ g$ homotopic to $\mathrm{id}_Y$, the homotopies not required to fix basepoints. Then for every $x_0 \in X$ and every $n \ge 1$, the induced homomorphism $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, f(x_0))$, $f_*[\alpha] = [f \circ \alpha]$, is a group isomorphism.

## Proof sketch

For a homotopy $\varphi_t\colon X \to X'$ and the path $h(t) = \varphi_t(x_0)$, the change of basepoint along a homotopy gives $\varphi_{0*} = \beta_h \varphi_{1*}$ on $\pi_n$. Apply this to $g f \simeq \mathrm{id}_X$. By functoriality of induced homomorphisms, $g_* f_* = (gf)_*$, which equals $\beta_h$ times the identity and is an isomorphism by the change-of-basepoint isomorphism theorem. Hence $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, f(x_0))$ is injective. The same argument for $fg \simeq \mathrm{id}_Y$ at the basepoint $f(x_0)$ makes $g_*\colon \pi_n(Y, f(x_0)) \to \pi_n(X, gf(x_0))$ injective. Since $g_* f_*$ is bijective and $g_*$ is injective, $f_*$ is also surjective.

## Expansion

A good expansion of this node links each result it uses: Homotopy equivalence: a continuous map $\varphi\colon X \to Y$ between topological spaces with a continuous map $\psi\colon Y \to X$ (a homotopy inverse) such that $\psi \circ \varphi \simeq \mathrm{id}_X$ and $\varphi \circ \psi \simeq \mathrm{id}_Y$; If $\varphi_t\colon X \to Y$ is a homotopy and $h$ is the path $t \mapsto \varphi_t(x_0)$, then $\varphi_{0*} = \beta_h \circ \varphi_{1*}$ on $\pi_n(X, x_0)$ for every $n \ge 1$, where $\beta_h$ is the change-of-basepoint isomorphism; Change of basepoint: a path γ from x_0 to x_1 induces an isomorphism π_n(X, x_1) → π_n(X, x_0) that depends only on the homotopy class of γ rel endpoints.

## Depends on

- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*\[\alpha\] = \[f \circ \alpha\]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](homotopy-group-induced-homomorphism.md)

## Proof depends on

- [Homotopy of continuous maps](../homotopy.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
