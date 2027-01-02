# Singular homology functor

Let $\mathcal A$ be a preadditive category with coproducts indexed by sets in the universe of the spaces and with homology for complexes. For $n\geq 0$, the $n$-th singular homology functor sends a coefficient object $A\in\mathcal A$ and a topological space $X$ to $H_n(C_*(X;A))$, the $n$-th homology object of its [singular chain complex](singular-chain-complex-functor.md). The construction is functorial in both $A$ and $X$: it defines a functor $\mathcal A\to(\mathbf{Top}\to\mathcal A)$.

## Remarks

The source's claims beyond the statement above. For integer coefficients, see [the map induced on chains and homology](singular-homology/relative-homology-induced-homomorphism.md) with both subspaces empty, [the zeroth homology of a nonempty path-connected space](singular-homology/h0-path-connected.md), and [naturality of the class of a point](../../not-yet-classified/homology-zero/point-homology-class-naturality.md).

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf), ENS, 2009–2010: [§5.1, pp. 103–104](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=103) and [§5.2, pp. 110–114](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=110), for cycle representatives and induced maps with coefficients in a commutative ring, in particular the integers.
