# Local correction of parity

Suppose a sign-valued oracle on the Boolean cube disagrees
with a parity on at most an $\varepsilon$ fraction of inputs. For each fixed input $x$, query the
oracle at a uniform point $y$ and at its translate $yx$, and multiply the answers. The probability
of returning the wrong parity at $x$ is at most $2\varepsilon$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §1.6, Proposition 1.31, p. 33.
