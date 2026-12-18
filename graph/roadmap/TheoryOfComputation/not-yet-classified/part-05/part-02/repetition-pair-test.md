# Testing whether a word is constant

In a nonempty finite binary word, let $d$ be the smaller
of the fractions of zeros and ones. Sampling two positions independently with replacement
and rejecting when their bits differ has rejection probability $2d(1-d)$, which is at least
$d$. Thus the two-query test has perfect completeness and rejection rate one with respect to
distance from the nearer constant word.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Example 7.12, p. 179, states the two-query test and its rejection probability in squared-bias form. Exercise 7.4, p. 195, asks for verification. The equivalent expression $2d(1-d)$ and guarantee are proved here.
