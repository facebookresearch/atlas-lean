# Exact fourth-moment change along a multilinear replacement sequence

Let a real score on $n$ coordinates be affine in each coordinate separately. Independently
at each position sample a uniform seed from a finite nonempty alphabet. Two real generators
at that position have matching moments through order three. Replace the generators from
left to right. The change in the score's fourth moment is the sum, over positions, of the
new minus old fourth input moment times the mean fourth power of the score's slope in that
coordinate, evaluated with earlier generators new and later generators old. In particular
matching fourth moments make the full fourth moments agree; no boundedness or symmetry
of the generated values is required beyond finiteness of the seed alphabet.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The Basic Invariance Principle and (11.29)–(11.30), pp. 359–361, use coordinate replacement and matching moments to bound smooth-test errors. The exact signed fourth-moment identity for the finite replacement sequence is proved here.
