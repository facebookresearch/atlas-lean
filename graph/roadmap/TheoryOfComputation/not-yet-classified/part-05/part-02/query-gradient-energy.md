# Gradient energy and influence of a query score

Take a real score on the uniform $n$-bit cube. At each input form the Euclidean vector
whose coordinate is half the score difference between setting that bit positively and
negatively, with the other bits unchanged. Total influence is its mean squared norm.
For a sign-valued score, its squared norm at each individual input counts the bits whose
flip changes the answer.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, equation (2.4), Definition 2.34, and Proposition 2.35, p. 51.
