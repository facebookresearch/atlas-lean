# Curtis–Hedlund–Lyndon theorem over countable groups

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$
[subshifts](subshifts-on-groups.md), and $\tau \colon X \to Y$ a map. Then $\tau$ is a
[cellular automaton](cellular-automata-on-groups.md) if and only if it is *equivariant*, $\tau(gx) = g\tau(x)$
for all $g \in G$ and $x \in X$, and continuous for the topologies $X$ and $Y$ inherit from the prodiscrete
topologies of [$A^G$ and $B^G$](group-configurations.md). Moreover, if $S$ is a memory set of $\tau$, then
$\tau(X \cap V(x, \Omega S)) \subseteq V(\tau(x), \Omega)$ for every $x \in X$ and every finite $\Omega \subseteq G$.

This extends the [Curtis–Hedlund–Lyndon theorem on $\mathbb{Z}^d$](../curtis-hedlund-lyndon-theorem-on-z-d.md),
the case $G = \mathbb{Z}^d$, $A = B$, $X = Y = A^G$, and the one-dimensional
[Curtis–Hedlund–Lyndon theorem](../../../../Dynamics/topological-symbolic-dynamics/curtis-hedlund-lyndon-theorem/curtis-hedlund-lyndon.md),
to any countable group, to subshift domains and codomains, and to different input and output alphabets; unlike the
[version with an arbitrary discrete output alphabet](../../../../Dynamics/topological-symbolic-dynamics/curtis-hedlund-lyndon-theorem/curtis-hedlund-lyndon-general.md),
it keeps $B$ finite.

**Proof sketch.** Suppose $\tau$ has memory set $S$ and local map $\mu$. Then
$\tau(gx)(h) = \mu((h^{-1}gx)|_S) = \mu(((g^{-1}h)^{-1}x)|_S) = \tau(x)(g^{-1}h) = (g\tau(x))(h)$. If $x, y \in X$
agree on $\Omega S$, they agree on $gS$ for each $g \in \Omega$, so $\tau(x)$ and $\tau(y)$ agree on $\Omega$; this
is the displayed inclusion, and as cylinders form neighborhood bases it gives continuity. Conversely, let $\tau$ be
equivariant and continuous. The map $\varphi(x) = \tau(x)(1_G)$ is continuous into the discrete set $B$, so each
$x \in X$ has a finite $\Omega_x$ with $\varphi$ constant on $X \cap V(x, \Omega_x)$. Being closed in the compact
space $A^G$, $X$ is compact, so finitely many of these sets, for $x$ in a finite $F \subseteq X$, cover $X$. Put
$S = \bigcup_{x \in F} \Omega_x$. If $y, z \in X$ agree on $S$ and $y \in V(x_0, \Omega_{x_0})$ with $x_0 \in F$,
then $z \in V(x_0, \Omega_{x_0})$ as well, so $\varphi(y) = \varphi(z)$. Hence $\varphi(x) = \mu(x|_S)$ for some
$\mu \colon A^S \to B$ (chosen arbitrarily off $X_S$, which uses $B \ne \emptyset$), and
$\tau(x)(g) = (g^{-1}\tau(x))(1_G) = \tau(g^{-1}x)(1_G) = \mu((g^{-1}x)|_S)$.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)
- [Subshifts over monoids and groups](subshifts-on-groups.md)
- [Configurations and translation shifts](group-configurations.md)

## Proof depends on

- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Tychonoff's theorem](../../../../Topology/compactness/compact-sets-and-compact-spaces/tychonoff-theorem.md)
- [Finite topological spaces are compact](../../../../Topology/compactness/compact-sets-and-compact-spaces/finite-topological-space-compact.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/compact-sets-and-compact-spaces/closed-subset-compact.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.2, Theorem 3.8 and its proof (which opens with $\tau \colon X \to X$ where $\tau \colon X \to Y$ is meant), credited there to G. A. Hedlund, "Endomorphisms and automorphisms of the shift dynamical system", *Mathematical Systems Theory* 3 (1969), 320–375.
