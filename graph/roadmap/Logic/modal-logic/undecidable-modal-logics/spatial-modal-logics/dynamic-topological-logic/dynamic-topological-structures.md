# Dynamic topological structures

A *dynamic topological structure* on a set $T$, possibly empty, is a pair $\mathfrak{F} = (\mathfrak{T}, f)$ consisting of a [topology](../../../../../Topology/topological-spaces/topological-space.md) $\mathfrak{T}$ on $T$ and a [continuous map](../../../../../Topology/topological-spaces/continuous-map.md) $f : T \to T$, with $\mathfrak{T}$ on both domain and codomain.

The additional condition [*with a homeomorphism*](https://github.com/facebookresearch/atlas-lean/blob/7fcd8a7a14fb9b5ede4a08bb1d3ae012672cf4dc/library/CSLibExt/Logics/Modal/DynamicTopologicalStructure.lean#L72-L74) means that $f$ itself is a [homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md) of $(T,\mathfrak{T})$ onto itself.

## Sources

- Source: D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, [*Non-primitive recursive decidability of products of modal logics with expanding domains*](https://doi.org/10.1016/j.apal.2006.01.001), *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, for the continuous map convention, [revised preprint of 19 November 2005](http://web.archive.org/web/20080419011516/http://www.dcs.kcl.ac.uk/staff/kuag/publi/expand.ps), Section 4, p. 24 (not read; unverified).
- Source: B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, [*On dynamic topological and metric logics*](https://doi.org/10.1007/s11225-006-9005-x), *Studia Logica* 84(1):129–160, 2006, for the homeomorphism convention, [version submitted on 10 February 2005](http://titan.dcs.bbk.ac.uk/~roman/papers/dynamo-app.ps), Section 2, p. 3 (not read; unverified).
