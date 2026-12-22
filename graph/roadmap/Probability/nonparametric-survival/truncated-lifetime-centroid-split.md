# Unique least-squares split of a lifetime below a finite deadline

A unit-rate exponential lifetime is known to lie below $T>0$. Report which side of
an interior threshold contains it, using the corresponding conditional mean to predict
the time. With $P(x)=1-e^{-x}$ and $A(x)=1-(1+x)e^{-x}$, minimizing prediction error
maximizes the sum of the two squared bin first moments divided by their bin masses.
The unique optimum solves $x=m(x)+m(T-x)$, where $m(z)=1-z/(e^z-1)$. The objective
strictly increases before that split and strictly decreases afterwards.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 8.8, p. 236, asks for a coordinate-mean decomposition in a finite product space. The unique two-bin centroid split of an exponential lifetime known to be below a finite deadline is proved here.
