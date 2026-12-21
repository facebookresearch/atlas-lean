# Influence requires inspection

Run an exact randomized decision tree for $f$, a finitely
supported mixture of deterministic trees each computing $f$, under independent Bernoulli inputs
with parameter $p$ on a finite coordinate set. For each coordinate, the probability of a pivotal
input is bounded by the probability that the algorithm reads the coordinate. In particular the
sign-valued $p$-biased influence, equal to $4p(1-p)$ times that pivotal probability, satisfies
the same upper bound. Repeated inspections count only once in the probability of reading.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 8.45(a), p. 243, asks for an influence upper bound by the probability of querying a coordinate. Proposition 8.45, p. 223, identifies biased sign influence with normalized pivotal probability. The unscaled pivotal bound and the scaled inequality for a finite mixture of exact trees admitting repeated inspections are proved here.
