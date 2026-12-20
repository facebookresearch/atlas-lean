# Compiling sign folding and noise into local queries

A Boolean verifier makes $q$
nonadaptive queries to a table on the sign cube. For each query independently, choose a fair
sign and a mask from a nonempty uniform finite seed set. Negate the whole query if the sign
is negative, multiply it coordinatewise by the mask, query the table, and correct the returned
sign by the chosen sign. For each original verifier seed, this is exactly the acceptance
probability obtained by sampling independent sign answers with means given by the odd part of
the mask-averaged table. The decision predicate and query count do not change. On dictator
$i$, an accepting seed retains acceptance with probability at least $(1-p_i)^q$, where $p_i$
is the mask's probability of flipping coordinate $i$. This includes independent coordinate
noise and does not require that the original queries be distinct.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercises 7.23–7.25, pp. 199–200, ask about sign folding and smoothing a local test by the usual cube noise. The single transformation for arbitrary finite mask laws, its conditional acceptance identity and coordinate-specific dictator guarantee are proved here.
