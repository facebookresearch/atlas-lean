# Principal G-bundle and connection one-form

A smooth principal $G$-bundle $\pi : P \to M$ is an equivariantly locally trivial fiber bundle with a free, fiber-transitive right Lie-group action of $G$. A principal connection is a $\mathfrak{g}$-valued one-form $\omega \in \Omega^1(P; \mathfrak{g})$ that reproduces fundamental vertical vectors and transforms equivariantly under the adjoint action of $G$.

Let $G$ be a Lie group with Lie algebra $\mathfrak{g}$ and let $M$ be a smooth manifold without boundary.

1. (**Principal $G$-bundle.**) A smooth surjection $\pi : P \to M$ with a smooth right action $P \times G \to P$, $(p, g) \mapsto R_g(p) = p \cdot g$, is a **principal $G$-bundle** if $G$ acts freely and transitively on each fiber $\pi^{-1}(x)$ and every $x \in M$ has an open neighborhood $U$ with a $G$-equivariant diffeomorphism $\psi : \pi^{-1}(U) \xrightarrow{\sim} U \times G$ over $U$.
2. (**Principal connection one-form.**) For $X \in \mathfrak{g}$, let $X^\sharp_p = \left.\frac{d}{dt}\right|_{t=0}(p \cdot \exp(tX))$ be the fundamental vertical vector field. A **connection one-form** on $P$ is a smooth $\mathfrak{g}$-valued $1$-form $\omega \in \Omega^1(P; \mathfrak{g})$ satisfying $\omega(X^\sharp) = X$ for all $X \in \mathfrak{g}$ and $(R_g)^* \omega = \operatorname{Ad}(g^{-1}) \omega$ for all $g \in G$.

The kernel $H_p = \ker(\omega_p) \subset T_p P$ defines a $G$-invariant horizontal distribution complementary to $\ker(d\pi)$. Every principal $G$-bundle over a paracompact smooth manifold admits a connection via partitions of unity.

## Depends on

- [Lie group](../../../lie-theory/lie-groups/lie-group/lie-group.md)
- [Existence of smooth partitions of unity](../../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Proof depends on

- [Lie group](../../../lie-theory/lie-groups/lie-group/lie-group.md)
- [Existence of smooth partitions of unity](../../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Ch. I §5 and Ch. II §1, pp. 50–66.
- L. W. Tu, [*Differential Geometry: Connections, Curvature, and Characteristic Classes*](https://doi.org/10.1007/978-3-319-55084-8), Springer GTM 275, 2017, Ch. 6, §§27–28.
