# Least square error of a fixed parity sketch

On $n$ uniform signs, observe a fixed list of $m$ parities. Let $K$ consist of the sign
words giving positive answers to all measurements. Retain a frequency if its parity is
positive on every word in $K$. For any real target, the sum of its retained Fourier terms
is a function of the sketch. For every real decoder its mean squared prediction error
is the sum of the squared omitted coefficients plus its mean squared discrepancy from
that retained sum. Thus the omitted mass is the exact minimum error, even for redundant
measurements or an empty sketch.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Propositions 3.11–3.12, pp. 72–73, and the Poisson summation formula, p. 78, give Fourier formulas for subspaces and affine restrictions. The least-squares characterization and exact error for the supplied parity measurements are proved here.
