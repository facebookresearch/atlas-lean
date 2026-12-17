# Leaf count controls the Fourier tail of a decision tree

For a Boolean decision tree
with $s$ leaves, the squared Fourier coefficients of its sign output at degrees above $d$ sum
to at most $s/2^{d+1}$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 3.17, p. 74, gives concentration through degree $\log_2(s/\varepsilon)$ for a size-$s$ tree in the book’s model. Exercise 3.22, p. 87, asks for a proof using truncation. Here $d$ is any natural cutoff, and the bound for levels strictly above $d$ permits repeated queries.
