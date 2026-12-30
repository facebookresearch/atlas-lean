# Species exchange and the free band at an outer piece

Fix $R,z>0$ in Ruelle's rectangle with mesh $\delta=R/(3\sqrt{2})$.
Let $\gamma$ be a possible outer piece of $\ell$ edges. Write $Z(\gamma)$
for the contribution to the restricted partition function $Z$ from
configurations in which $\gamma$ occurs as an outer piece.

For such a configuration off the grid lines, exchange $A$ and $B$ at every
position interior to $\gamma$. The exchanged configuration is allowed, the
band $G_\gamma$ is empty, and any finite collection of $A$ particles can be
inserted there without violating the exclusion or the boundary condition.
The corresponding partition-function comparison is

$$
Z\ge Z(\gamma)\exp(z|G_\gamma|),
\qquad |G_\gamma|\ge \tfrac12\ell\delta^2,
$$

where $|G_\gamma|$ is the band's area.

## Depends on

- [Ruelle's rectangle](ruelle-grid.md): the restricted sum $Z$ at equal activities.
- [Contour pieces](ruelle-contour-pieces.md): outer occurrence, interior and band.

## Proof depends on

- [Free Widom–Rowlinson weights](widom-rowlinson-free-gas.md): exchange of the species and the one-species partition sum in the band.

## Sources

- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), pp. 1040–1041, proof of (2), steps (a)–(b) and the estimates for $Z(\gamma)$ and $Z_G$.
