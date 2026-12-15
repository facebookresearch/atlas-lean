# Topological mixing of a dynamical system

Let $M$ be a [compact](../../../Topology/topological-spaces/compact-space.md) connected manifold. Let the time set $\mathcal T$ be $\mathbb Z$ for the iterates $f^t$ of a diffeomorphism $f:M\to M$, or $\mathbb R$ for a flow $(f^t)$ on $M$. Let $B\subset M$ be invariant, meaning that $f^t(B)=B$ for every $t\in\mathcal T$, and give $B$ its relative topology.

The dynamical system $(f^t)$ is **topologically mixing on $B$** if, for every two nonempty relatively open sets $O_1,O_2\subset B$, there is a real threshold $T$ such that

$$
\text{for every }t\in\mathcal T\text{ with }|t|\ge T,
\qquad O_1\cap f^t(O_2)\ne\varnothing.
$$

Here $f^t(O_2)=\{f^t(x):x\in O_2\}$. The quantifier is over nonempty open sets, and the time condition uses both signs of $t$ and includes equality $|t|=T$. If $B=\varnothing$, there are no such pairs of open sets and the defining condition is vacuous.

## Depends on

- [Anosov diffeomorphism of a compact connected manifold](anosov-diffeomorphism.md)
- [Anosov flow and hyperbolic cotangent splitting](../../../Analysis/operator-theory/microlocal-anosov-dynamics/anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Expansion

- Define smooth manifolds with a Riemannian metric, $C^{1+\alpha}$ diffeomorphisms and flows, tangent spaces, the tangent bundle and its continuous subbundles (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).

## Sources

- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", *Journal of Statistical Physics* 95 (1999), 393–468, [doi:10.1023/A:1004593915069](https://doi.org/10.1023/A:1004593915069); arXiv copy [chao-dyn/9812032v1](https://arxiv.org/abs/chao-dyn/9812032v1), Chapter 2, Section 2, for discrete and continuous time, and Chapter 2, Section 4, the final mixing footnote: "i.e., for any two nonempty open sets $O_1$, $O_2\subset B$, there is $T$ such that $O_1\cap f^tO_2\ne\emptyset$ for $|t|\ge T$."
