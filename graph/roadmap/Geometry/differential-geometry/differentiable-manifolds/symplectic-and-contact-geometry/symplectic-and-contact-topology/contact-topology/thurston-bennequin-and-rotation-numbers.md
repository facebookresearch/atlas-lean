# Thurston–Bennequin number and rotation number of a Legendrian knot

Every oriented null-homologous Legendrian knot in a contact three-manifold carries two classical Legendrian isotopy invariants: the Thurston–Bennequin framing number and the rotation number relative to a Seifert surface, both computable combinatorially from a front diagram.

Let $(M, \xi = \ker\alpha)$ be an oriented co-oriented contact $3$-manifold, and let $L \subset (M, \xi)$ be an oriented null-homologous Legendrian knot bounding a compact oriented embedded Seifert surface $\Sigma \subset M$.

1. **Thurston–Bennequin number:** Pushing $L$ slightly off itself along the Reeb vector field $R_\alpha$ (or equivalently along a nowhere-zero section of $\xi|_L$ transverse to $TL$) produces a parallel knot $L'$ disjoint from $L$. The **Thurston–Bennequin number** is the linking number

    $$
    \operatorname{tb}(L) = \operatorname{lk}(L, L') \in \mathbb Z,
    $$

    measuring the twist of the contact framing relative to the Seifert framing (independent of the choice of Seifert surface $\Sigma$, because $L'$ is itself null-homologous).

2. **Rotation number:** Since $\Sigma$ has nonempty boundary, the oriented $2$-plane bundle $\xi|_\Sigma$ is trivializable; the **rotation number** $\operatorname{rot}(L, [\Sigma]) \in \mathbb Z$ is the winding number of the oriented tangent vector field to $L$ inside a global trivialization of $\xi|_\Sigma$ (independent of $[\Sigma]$ when $e(\xi) = 0$).

3. **Front-diagram formulas in $(\mathbb R^3, \xi_{\mathrm{std}})$:** For a generic front projection $\Pi_F(L)$ with writhe $w(\Pi_F(L))$, $c_{\mathrm{up}}$ upward-oriented cusps, and $c_{\mathrm{down}}$ downward-oriented cusps (total cusps $c = c_{\mathrm{up}} + c_{\mathrm{down}}$),

    $$
    \operatorname{tb}(L) = w(\Pi_F(L)) - \frac{1}{2}\,c, \qquad \operatorname{rot}(L) = \frac{1}{2}(c_{\mathrm{down}} - c_{\mathrm{up}}).
    $$

    Both $\operatorname{tb}(L)$ and $\operatorname{rot}(L, [\Sigma])$ are invariant under Legendrian isotopy.

## Depends on

- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)
- [Legendrian submanifolds, Legendrian knots, and front/Lagrangian projections](legendrian-submanifolds-and-legendrian-knots.md)

## Proof depends on

- [Existence, uniqueness, and invariance of the Reeb vector field](reeb-vector-field-existence-and-uniqueness.md)
- [Legendrian submanifolds, Legendrian knots, and front/Lagrangian projections](legendrian-submanifolds-and-legendrian-knots.md)

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), §3.5, Proposition 3.5.9 and Proposition 3.5.19 (Classical invariants $\operatorname{tb}$ and $\operatorname{rot}$ and front-diagram formulas).
- J. B. Etnyre, *Legendrian and transversal knots*, in *Handbook of Knot Theory*, Elsevier, 2005, 105–185, §2.6, [doi:10.1016/B978-044451452-3/50004-6](https://doi.org/10.1016/B978-044451452-3/50004-6).
