# Adding independent noise preserves fooling for translation-closed tests

Suppose a
probability density $p$ estimates the uniform mean of every real test in a translation-closed
class on the Boolean cube to within $\varepsilon$. For every other probability density $q$, the
convolution $p*q$ is a probability density and has the same error guarantee on the class.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 6.29, p. 167, asks whether adding independent noise to a fooling density preserves its tolerance for every translation-closed class. The convolution normalization and unchanged error bound are proved here.
