# Topological transitivity of a dynamical system

Let $M$ be a [compact](../../../Topology/topological-spaces/compact-space.md) connected manifold. Let the time set $\mathcal T$ be $\mathbb Z$ for the iterates $f^t$ of a diffeomorphism $f:M\to M$, or $\mathbb R$ for a flow $(f^t)$ on $M$. Let $B\subset M$ be invariant, meaning that $f^t(B)=B$ for every $t\in\mathcal T$, and give $B$ its relative topology.

The dynamical system $(f^t)$ is **topologically transitive on $B$** if there is a point $x\in B$ whose orbit is dense in $B$:

$$
\overline{\{f^t(x):t\in\mathcal T\}}^{\,B}=B.
$$

The bar denotes closure in $B$. The defining condition requires $x\in B$, including when $B=\varnothing$; in that case the existential condition is false.

## Depends on

- [Anosov diffeomorphism of a compact connected manifold](anosov-diffeomorphism.md)
- [Anosov flow and hyperbolic cotangent splitting](../../../Analysis/operator-theory/microlocal-anosov-dynamics/anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Expansion

- Define smooth manifolds with a Riemannian metric, $C^{1+\alpha}$ diffeomorphisms and flows, tangent spaces, the tangent bundle and its continuous subbundles (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).

## Sources

- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", *Journal of Statistical Physics* 95 (1999), 393–468, [doi:10.1023/A:1004593915069](https://doi.org/10.1023/A:1004593915069); arXiv copy [chao-dyn/9812032v1](https://arxiv.org/abs/chao-dyn/9812032v1), Chapter 2, Section 2, for discrete and continuous time, and Chapter 2, Section 3, the topological-transitivity footnote: "$(f^t)$ is topologically transitive on $B$ if there is $x\in B$ such that the orbit $(f^tx)$ is dense in $B$."
