# Connection probabilities of bond percolation in graphs of bounded degree

Let $G$ be a finite simple graph in which every vertex has degree at most $\Delta\ge2$, let $0\le p\le1$ with $(\Delta-1)p<1$, and let $P_p$ be independent bond percolation on $G$ with parameter $p$: every edge is open with probability $p$, independently. For distinct vertices $x,y$ in the same connected component of $G$, so that their graph distance $d(x,y)$ is a positive integer,

$$
P_p(x\leftrightarrow y)\le\frac{\Delta}{\Delta-1}\cdot\frac{\bigl((\Delta-1)p\bigr)^{d(x,y)}}{1-(\Delta-1)p},
$$

where $x\leftrightarrow y$ is the event that a path of open edges joins $x$ and $y$. If $x$ and $y$ lie in different components of $G$, this event is empty and $P_p(x\leftrightarrow y)=0$. The event $x\leftrightarrow y$ is increasing.

## Depends on

- [Bernoulli edge product](../../../StatisticalMechanics/random-cluster-model/random-cluster-measures-on-finite-graphs/edge-product.md), the Bernoulli product weight of an edge configuration, here with the same parameter $p$ on every edge

## Proof depends on

- The number of paths of length $k\ge1$ without repeated vertices that start at a vertex of a graph of maximal degree $\Delta$ is at most $\Delta(\Delta-1)^{k-1}$, by counting the choices of the successive edges
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md), for the union over the open paths
- [Sum of a geometric tail](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md), with ratio $(\Delta-1)p<1$

## Expansion

Look for the statement in a textbook on percolation and cite it with an exact locator.

## Sources

- G. Grimmett, *Percolation*, 2nd ed., Grundlehren der mathematischen Wissenschaften 321, Springer, 1999, Chapter 1 (not read; unverified): background, for path counting in subcritical percolation.
- The statement in this form and its proof are derived here.
