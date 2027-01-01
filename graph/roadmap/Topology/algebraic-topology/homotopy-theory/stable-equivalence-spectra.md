# Stable equivalence: a map of sequential spectra inducing isomorphisms on all homotopy groups π_k, k ∈ Z

A map of sequential spectra is a sequence of based maps $f_n\colon E_n \to F_n$ satisfying $f_{n+1} \circ \sigma^E_n = \sigma^F_n \circ \Sigma f_n$ for all $n$. Such a map $f\colon E \to F$ induces homomorphisms $f_*\colon \pi_k E \to \pi_k F$ on the homotopy groups of the spectra, as the colimit of the maps $(f_n)_*$.

The map $f$ is a *stable equivalence* if $f_*\colon \pi_k E \to \pi_k F$ is an isomorphism for every $k \in \mathbb{Z}$.

## Depends on

- [Maps of sequential spectra and the groups $\pi_k E$](../stable-homotopy-theory/sequential-spectra.md)
- [Functoriality of homotopy groups](higher-homotopy-groups/homotopy-group-induced-homomorphism.md): the maps $(f_n)_*$ in degree $n+k\ge 2$.
- [Directed systems](../../../Order/ordered-sets/chains-directed-sets-and-maximality/compatibility-of-direct-system-maps/compatibility-of-direct-system-maps.md) of level homotopy groups.
- [Natural transformations](../../../CategoryTheory/categories-and-functors/natural-transformation.md): the map of directed systems with components $(f_n)_*$.
- [Maps out of a colimit](../../../CategoryTheory/limits-and-colimits/filtered-diagrams/maps-from-a-colimit-as-a-limit-of-hom-sets/the-hom-set-comparison-for-a-colimit.md): $f_*$ corresponds to the family $\iota_n^F\circ(f_n)_*$, where $\iota_n^F\colon\pi_{n+k}(F_n)\to\pi_k F$ is the colimit structure map.
- [Isomorphisms of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Sources

- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, Model categories of diagram spectra, Proceedings of the London Mathematical Society (3) 82 (2001), 441–512, Definition 7.2 and Proposition 8.7.
- For the induced map on colimits: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `CategoryTheory.Limits.colimMap` and `CategoryTheory.Limits.ι_colimMap` (by duality in `Mathlib/CategoryTheory/Limits/HasLimits.lean`, lines 241–254).
