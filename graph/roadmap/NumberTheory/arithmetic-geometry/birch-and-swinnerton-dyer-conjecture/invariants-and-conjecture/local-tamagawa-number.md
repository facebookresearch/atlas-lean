# Local Tamagawa number of an elliptic curve

For an elliptic curve $E$ over $\mathbb{Q}$ and a rational prime $p$, the local Tamagawa number $c_p = [E(\mathbb{Q}_p) : E^0(\mathbb{Q}_p)]$ is the index of the subgroup of points with nonsingular reduction in $E(\mathbb{Q}_p)$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ (or more generally over $\mathbb{Q}_p$) and let $p$ be a rational prime. Let $\mathcal{E}/\mathbb{Z}_p$ be the Néron model of $E/\mathbb{Q}_p$, with special fiber $\mathcal{E}_{\mathbb{F}_p}$, identity component $\mathcal{E}^0_{\mathbb{F}_p}$, and finite étale component group $\Phi_p = \mathcal{E}_p / \mathcal{E}_p^0$ (writing $\mathcal{E}_p = \mathcal{E}_{\mathbb{F}_p}$). Let $E^0(\mathbb{Q}_p) \subseteq E(\mathbb{Q}_p)$ be the subgroup of points whose reduction on a minimal Weierstrass equation over $\mathbb{Z}_p$ lies in the nonsingular locus $\tilde{E}_{\mathrm{ns}}(\mathbb{F}_p)$, equivalently the preimage of $\mathcal{E}_p^0(\mathbb{F}_p)$ under the Néron specialization map $\mathcal{E}(\mathbb{Z}_p) \to \mathcal{E}_p(\mathbb{F}_p)$.

The **local Tamagawa number** of $E$ at $p$ is the group index

$$
c_p = \bigl[E(\mathbb{Q}_p) : E^0(\mathbb{Q}_p)\bigr] = \bigl|\Phi_p(\mathbb{F}_p)\bigr|.
$$

Here $E(\mathbb{Q}_p) = \mathcal{E}(\mathbb{Z}_p)$ by the Néron mapping property, and the reduction homomorphism $E(\mathbb{Q}_p) \to \Phi_p(\mathbb{F}_p)$ is surjective: Hensel's lemma gives surjectivity of $\mathcal{E}(\mathbb{Z}_p) \to \mathcal{E}_p(\mathbb{F}_p)$ by smoothness of $\mathcal{E}$, and Lang's theorem ($H^1(\mathbb{F}_p, \mathcal{E}_p^0) = 0$) gives surjectivity of $\mathcal{E}_p(\mathbb{F}_p) \to \Phi_p(\mathbb{F}_p)$, yielding $c_p = |\Phi_p(\mathbb{F}_p)|$.

## Depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron model $\mathcal{E}/\mathbb{Z}_p$ and its special fiber
- [The smooth locus of a Weierstrass model](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/smooth-locus.md), for the nonsingular locus of the reduced Weierstrass model
- [A minimal equation with its scaling](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/minimal-weierstrass-equations/exists-is-integral-at-valuation-u.md), for a minimal Weierstrass model at $p$

## Proof depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the Néron mapping property $E(\mathbb{Q}_p) = \mathcal{E}(\mathbb{Z}_p)$
- [The smooth locus of a Weierstrass model](../../../../AlgebraicGeometry/elliptic-curves/over-local-fields-and-reduction/reduction-of-elliptic-curves/smooth-locus.md), identifying $E^0(\mathbb{Q}_p)$ with points reducing to the smooth locus

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VII, §6, pp. 200–201, and Appendix C, the notation preceding Conjecture C.16.5, p. 451.
- Joseph H. Silverman, [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), GTM 151, Springer, 1994, Chapter IV, §9, Corollary IV.9.2, p. 363.
