# Exact prediction risk of empirical parity coefficients from one shared sample

For a sign-valued response $f$ on $n$ fair bits, draw $m>0$ independent uniform labelled
points. For each parity in a fixed family $U$, average the product of the label and that
parity on the same $m$ points. Predict by the sum of the resulting weighted parities.
Averaged over the sample and an independent uniform test point, squared prediction error
is $1-W+(|U|-W)/m$, where $W$ is the sum of the true squared coefficients on $U$. Thus
the formula includes the error outside the retained family and the cost of estimation.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Theorem 3.29 and Propositions 3.30–3.31, pp. 79–81, especially the displayed squared-error decomposition on p. 81. The book analyzes parity estimation and decomposes the population squared error. The exact expected risk with one shared sample, including its finite-sample coefficient, is proved here.
