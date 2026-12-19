# Camia-Newman full scaling limit of critical percolation

The collection of all critical percolation cluster interfaces on the triangular lattice in a Jordan domain converges to the nested conformal loop ensemble with parameter six, built from chordal SLE(6) explorations.

**Theorem (Camia–Newman).** Let $D\subset\mathbb C$ be a bounded Jordan domain, and for $\delta>0$ let $D_\delta$ be its approximation by hexagons of the triangular lattice $\delta\mathbb T$ contained in $D$. Consider critical site percolation ($p=\tfrac12$) on the hexagons of $D_\delta$ with monochromatic (say blue) boundary condition, and let $\mathcal L_\delta$ be the collection of all interfaces between black and white clusters, a random countable family of loops in $\overline D$. Let $\mathcal S_D$ be the space of continuous curves in $\overline D$ modulo monotone reparametrization, with the uniform metric $d(\gamma_1,\gamma_2)=\inf\sup_{t\in[0,1]}|\gamma_1(t)-\gamma_2(t)|$, and let $\Omega_D$ be the space of closed subsets of $\mathcal S_D$ with the induced Hausdorff metric, a complete separable metric space; a family of loops is identified with its closure in $\mathcal S_D$ (accumulation points may include constant curves). Then $\mathcal L_\delta$ converges in distribution as $\delta\to0$ to a random countable family $\mathcal L_D$ of loops in $\overline D$, the continuum nonsimple loop process (nested $\mathrm{CLE}_6$), which is constructed by an iterated procedure of chordal $\mathrm{SLE}_6$ explorations inside $D$ and inside the successive subdomains they cut out. The loops of $\mathcal L_D$ are nested and noncrossing but may touch themselves and each other, and the law of $\mathcal L_D$ is conformally invariant.

## Expansion

Define the space of loop collections with the Hausdorff metric induced by the uniform metric on curves, and prove tightness via Aizenman-Burchard regularity estimates that follow from RSW bounds. Construct a discrete exploration algorithm that finds all loops by successive chordal explorations, and show by convergence of each chordal interface to SLE_6 and locality that the discrete algorithm converges to the continuum construction. Use a priori arm estimates to show no loops are lost or created in the limit.

## Depends on

- [Convergence of the critical percolation exploration interface to $\mathrm{SLE}_6$](../conformal-invariance-of-percolation/percolation-interface-convergence-to-sle6.md)
- [Locality of $\mathrm{SLE}_6$](../schramm-loewner-evolution/sle6-locality.md)

## Proof depends on

- [Convergence of the critical percolation exploration interface to $\mathrm{SLE}_6$](../conformal-invariance-of-percolation/percolation-interface-convergence-to-sle6.md)
- [Locality of $\mathrm{SLE}_6$](../schramm-loewner-evolution/sle6-locality.md)
- [Russo–Seymour–Welsh theorem, two-sided form](../crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/rsw-box-crossing-two-sided.md)

## Sources

- F. Camia and C. M. Newman, Two-dimensional critical percolation: the full scaling limit, Communications in Mathematical Physics 268 (2006), 1-38, <https://doi.org/10.1007/s00220-006-0086-1>.
