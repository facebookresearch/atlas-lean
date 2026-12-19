# Constrained homogeneous random walks in the orthant

Constrained homogeneous random walks are Markov chains on the lattice points of the nonnegative orthant that move by unit steps whose distribution depends only on which coordinates are currently zero, with transition probabilities fixed on each face.

For $d\ge0$ let $\mathbb Z_+^d$ be the set of $d$-dimensional vectors with nonnegative integer entries. For $\Lambda\subseteq\{1,\dots,d\}$ the *face* $\mathbb Z_+^d(\Lambda)$ is the set of $z$ with $z_i>0$ for $i\in\Lambda$ and $z_i=0$ for $i\notin\Lambda$. A *constrained homogeneous random walk* in $\mathbb Z_+^d$ is a Markov chain $Q(t)$, $t=0,1,2,\dots$, given by nonnegative rational transition probabilities $p(\Lambda,\Delta)$ (each a fraction of integers) for $\Lambda\subseteq\{1,\dots,d\}$ and $\Delta\in\{-1,0,1\}^d$, with $\sum_\Delta p(\Lambda,\Delta)=1$ for each $\Lambda$ and $p(\Lambda,\Delta)=0$ whenever $\Delta_i=-1$ for some $i\notin\Lambda$; from a state on the face $\mathbb Z_+^d(\Lambda)$ it moves to $Q(t)+\Delta$ with probability $p(\Lambda,\Delta)$.

## Related topics

- [Transition probabilities by signed addition](../transition-apply.md): from $z$, the probability of reaching $y$ is the sum of the masses, on the face of $z$, of the increments $\Delta$ with $z + \Delta = y$.
- [Mass of a prescribed increment](../transition-apply-of-step.md): if $z + \Delta = y$, the transition probability from $z$ to $y$ is the mass of $\Delta$ on the face of $z$.
- [Point-mass rows](../deterministic-iff-point-mass.md): all the probabilities $p(\Lambda, \Delta)$ of a walk are $0$ or $1$ exactly when each face has an increment of probability one and all other increments have probability zero.

## Sources

- David Gamarnik, "On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks", *Mathematics of Operations Research* 32(2), 2007, pp. 257–265, doi:[10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247); locators follow arXiv:math/0204268v1 ([arXiv](https://arxiv.org/abs/math/0204268v1)): Section 3 (the model).
- Bjorn Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, doi:[10.1017/CBO9780511756306.015](https://doi.org/10.1017/CBO9780511756306.015); locators follow arXiv:1204.0299v2 ([arXiv](https://arxiv.org/abs/1204.0299v2)): Section 11 (Probability: the description of the walk).
