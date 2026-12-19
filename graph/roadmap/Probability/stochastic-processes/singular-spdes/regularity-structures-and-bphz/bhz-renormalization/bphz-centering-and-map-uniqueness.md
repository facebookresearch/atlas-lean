# Centering and uniqueness of the algebraic BPHZ map

Let $\boldsymbol\Pi:\mathcal T^{\mathrm{ex}}\to C^\infty(\mathbb R^d)$ be stationary and admissible, and assume $Z^{\mathrm{ex}}(\boldsymbol\Pi)\in\mathscr M^{\mathrm{ex}}_\infty$. Let $\iota_\circ$ map a basis tree in $B_\circ$ to its generator in the free algebra $\widehat{\mathcal T}_-^{\mathrm{ex}}$. Define the character $g^-(\boldsymbol\Pi)$ of that hatted algebra by multiplicative extension of

$$
g^-(\boldsymbol\Pi)(\iota_\circ\tau)=\mathbb E[(\boldsymbol\Pi\tau)(0)]
\qquad(\tau\in B_\circ).
$$

Let $g_{\mathrm{BPHZ}}=g^-(\boldsymbol\Pi)\circ\widetilde A_-^{\mathrm{ex}}$, a character on the negative Hopf quotient, and let

$$
\widehat{\boldsymbol\Pi}=(g_{\mathrm{BPHZ}}\otimes\boldsymbol\Pi)\Delta_-^{\mathrm{ex}}.
$$

Among the random maps $(g\otimes\boldsymbol\Pi)\Delta_-^{\mathrm{ex}}$ for $g\in\mathcal G_-^{\mathrm{ex}}$, the map $\widehat{\boldsymbol\Pi}$ is the unique one satisfying

$$
\mathbb E[(\widehat{\boldsymbol\Pi}\tau)(h)]=0
\qquad\text{for every }h\in\mathbb R^d\text{ and }
\tau\in B^-_\circ:=\{\sigma\in B_\circ:|\sigma|_-<0\}.
$$

The set $B^-_\circ$ is finite. The assertion of uniqueness here is for the renormalized random map.

## Depends on

- [Stationarity of an admissible BHZ map](stationary-admissible-bhz-maps.md)
- [The negative twisted antipode for extended BHZ trees](negative-twisted-antipode.md)
- [The negative character action on admissible BHZ models](negative-character-action-on-admissible-models.md)

## Proof depends on

- [The negative twisted antipode for extended BHZ trees](negative-twisted-antipode.md)
- [Cointeraction of the positive and negative BHZ coactions](cointeraction-of-bhz-coactions.md)
- [The negative character action on admissible BHZ models](negative-character-action-on-admissible-models.md)
- [Stationarity of an admissible BHZ map](stationary-admissible-bhz-maps.md)
- [Finite degree sublevels of a subcritical tree rule](subcritical-rule-finite-degree-sublevels.md)

## Expansion

Separate the origin-centering calculation for negative generators not planted by a positive type from the induction for positively planted trees using (6.27). Extend centering from the origin using (6.28) and the polynomial action. For uniqueness use (6.29) and the first generator on which a competing character is nonzero, ordered by negative degree and then the number of colourless edges.

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, (6.24)–(6.25) and Theorem 6.18 with (6.26)–(6.29), pp. 1135–1139, [published article](https://doi.org/10.1007/s00222-018-0841-x).
