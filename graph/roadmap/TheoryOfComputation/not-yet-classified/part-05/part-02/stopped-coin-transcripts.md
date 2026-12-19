# Relative entropy of a stopped binary query transcript

Take any finite binary stopping tree. At each internal node, read a fresh independent bit,
moving right on true and left on false; the node's speaker and test labels are ignored.
Give true probability $p$ in one experiment and $q$ in the other, with $0\lt p,q<1$. At a
leaf word $w$, let $P(w)$ and $Q(w)$ be the products of the respective bit probabilities.
Using natural logarithms, the relative entropy of these two leaf laws equals the mean
leaf depth under $P$ times $p\log(p/q)+(1-p)\log((1-p)/(1-q))$. A tree that stops at once
has depth and divergence zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Definition 8.70, pp. 234–235, describes the decision-tree sampling process, and §8.4, pp. 220–221, specifies a biased bit law. The natural-log relative-entropy identity for the two stopped fresh-bit experiments is proved here.
