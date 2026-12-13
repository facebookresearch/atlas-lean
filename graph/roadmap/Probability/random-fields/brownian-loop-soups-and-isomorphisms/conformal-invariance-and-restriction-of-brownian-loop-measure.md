# Conformal invariance and restriction property of the Brownian loop measure

The planar Brownian loop measure satisfies domain restriction ($\mu_{D'}^{\mathrm{loop}} = \mathbf{1}_{\{\gamma \subset D'\}}\mu_D^{\mathrm{loop}}$) and conformal invariance under every conformal bijection $\varphi : D \to D'$ up to Brownian time change; consequently every Brownian loop soup $\mathcal{L}_D^\alpha$ is conformally invariant.

Let $D, D' \subseteq \mathbb{C}$ be nonempty planar domains, and let $\mu_D^{\mathrm{loop}}$ be the Brownian loop measure on unrooted loops in $D$.

1. **Restriction property:** Whenever $D' \subseteq D$ is a subdomain, $\mu_{D'}^{\mathrm{loop}}$ equals the restriction of $\mu_D^{\mathrm{loop}}$ to unrooted loops whose trace lies entirely in $D'$:

$$
\mu_{D'}^{\mathrm{loop}}(A) = \mu_D^{\mathrm{loop}}\bigl(\{\gamma \in A : \gamma \subset D'\}\bigr)
$$

for every measurable set $A$ of unrooted loops in $D'$.

2. **Conformal invariance:** Let $\varphi : D \to D'$ be a conformal bijection. For any unrooted loop $\gamma$ in $D$, let $\Phi(\gamma)$ denote the unrooted loop in $D'$ traced by $\varphi \circ \gamma$ reparameterized by the Brownian time change $s(u) = \int_0^u |\varphi'(\gamma(r))|^2\,dr$. Then the pushforward of $\mu_D^{\mathrm{loop}}$ under $\Phi$ equals $\mu_{D'}^{\mathrm{loop}}$:

$$
\Phi_* \mu_D^{\mathrm{loop}} = \mu_{D'}^{\mathrm{loop}}.
$$

3. **Invariance of the loop soup:** For every $\alpha > 0$, the image $\Phi(\mathcal{L}_D^\alpha)$ of a Brownian loop soup on $D$ has the law of $\mathcal{L}_{D'}^\alpha$, and for $D' \subseteq D$ the subset of loops of $\mathcal{L}_D^\alpha$ contained in $D'$ has the law of $\mathcal{L}_{D'}^\alpha$ and is independent of the loops intersecting $D \setminus D'$.

## Depends on

- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)

## Proof depends on

- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)

## Sources

- G. F. Lawler and W. Werner, *The Brownian loop soup*, Probab. Theory Related Fields 128 (2004), 565–588, [Springer](https://doi.org/10.1007/s00440-003-0319-6), Proposition 6 and Section 3.
