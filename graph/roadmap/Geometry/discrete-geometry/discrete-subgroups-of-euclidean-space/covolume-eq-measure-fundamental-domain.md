# The covolume is the measure of any fundamental domain

Let $E$ be a finite-dimensional real normed vector space with its Borel $\sigma$-algebra and an
additive Haar measure $\mu$, and let $L \subseteq E$ be a [lattice](z-lattice.md): an additive
subgroup, discrete in the subspace topology, that spans $E$ over $\mathbb{R}$. If $F \subseteq E$ is
any fundamental domain of $L$ for $\mu$ (a $\mu$-null-measurable set such that for $\mu$-almost
every $x$ some translate $v + x$, $v \in L$, lies in $F$, and whose translates $v + F$, $v \in L$,
pairwise meet in null sets), then the [covolume](covolume.md) of $L$ is its measure:

$$\operatorname{covol}_\mu(L) = \mu(F),$$

where the right-hand side is $\mu(F)$ read as a real number (with $\infty$ read as $0$).

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), Definition 5 and the paragraph after it (the special case of fundamental
  parallelepipeds: their volume does not depend on the basis).
