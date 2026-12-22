# Reverse Pearson risk counts the categories that can actually occur

Take $n>0$ independent draws from a probability law $p$ on a finite nonempty alphabet of
size $k$, and let $f$ be its empirical frequency vector. The expected Pearson divergence
of $f$ from $p$, with denominator $p_j$, is $(s-1)/n$ where $s$ counts the positive masses
of $p$. Any outcome of positive sampling probability has zero count at all missing categories,
so only positive reference coordinates contribute. The largest such risk over the whole
simplex is $(k-1)/n$, and is attained.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.9(a), p. 664. The exercise asks for the empirical risk formula $(k-1)/n$ on $k$ categories. The exact support-size formula, behavior at missing categories and attained worst value over the simplex are proved here; no lower bound over all estimators is claimed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
