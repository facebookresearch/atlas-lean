# Multiway testing inherits the slowest pairwise overlap exponent

Fix finitely many labels with at least two distinct choices. At each sample size take finite
nonempty observations and positive joint masses for label and observation, summing to one.
Use a decoder that picks a label of greatest joint mass. Its error is least among deterministic
decoders. It lies between the largest pair overlap and the sum of all ordered distinct pair
overlaps; an overlap sums the smaller of the two weighted masses at each observation.
If each overlap has a limiting negative log per sample, the same limit for the decoder's error
is the smallest of those limits. All logarithms are natural; the observation type may vary
with sample size.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part III, Exercise III.29(a), (III.13), p. 337, asks for the least pairwise Chernoff exponent for iid tests. The finite overlap bounds and the limit transfer below for positive joint tables with given pair exponents are proved here; no binary exponent formula is assumed to follow from the exercise. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
