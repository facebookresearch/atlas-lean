# Unramified Brauer group and birational invariance

For a smooth proper integral variety $X$ over a field $K$ of characteristic $0$, $\operatorname{Br}(X)$ embeds into $\operatorname{Br}(K(X))$ as the unramified Brauer group $\operatorname{Br}_{\mathrm{nr}}(K(X)/K)$ and is a stable birational invariant of $X$.

**Theorem (Grothendieck purity and birational invariance of $\operatorname{Br}(X)$).** Let $K$ be a field of characteristic $0$ and let $X$ be a smooth proper integral variety over $K$ with function field $K(X)$.

1. (**Injectivity and purity**) The restriction map to the generic point $\operatorname{Br}(X) \to \operatorname{Br}(K(X))$ is injective, and its image coincides with the intersection over all discrete valuations $v$ of $K(X)/K$ (equivalently, all codimension-$1$ points $x \in X^{(1)}$) of the kernels of the residue maps $\partial_v \colon \operatorname{Br}(K(X)) \to H^1(\kappa(v), \mathbb{Q}/\mathbb{Z})$:

$$
\operatorname{Br}(X) = \bigcap_{x \in X^{(1)}} \ker\Bigl(\partial_x \colon \operatorname{Br}(K(X)) \longrightarrow H^1\bigl(\kappa(x), \mathbb{Q}/\mathbb{Z}\bigr)\Bigr) = \operatorname{Br}_{\mathrm{nr}}(K(X)/K).
$$

2. (**Birational invariance**) If $X$ and $Y$ are smooth proper integral $K$-varieties that are birationally equivalent over $K$, then the induced isomorphism $K(X) \cong K(Y)$ restricts to a canonical isomorphism $\operatorname{Br}(X) \cong \operatorname{Br}(Y)$ (which preserves $\operatorname{Br}_0$ and $\operatorname{Br}_1$). In particular, if $X$ is $K$-rational (or stably $K$-rational), then $\operatorname{Br}(X) = \operatorname{Br}_0(X) = \operatorname{Br}(K)$.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)

## Proof depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)

## Sources

- Alexander Grothendieck, *Le groupe de Brauer III: Exemples et compléments*, in *Dix exposés sur la cohomologie des schémas*, North-Holland, 1968, §6–§7, pp. 88–188.
- Jean-Louis Colliot-Thélène and Alexei N. Skorobogatov, *The Brauer–Grothendieck Group*, Ergebnisse der Mathematik und ihrer Grenzgebiete 71, Springer, 2021, §3.7 and §6.2, <https://doi.org/10.1007/978-3-030-74248-5>.
