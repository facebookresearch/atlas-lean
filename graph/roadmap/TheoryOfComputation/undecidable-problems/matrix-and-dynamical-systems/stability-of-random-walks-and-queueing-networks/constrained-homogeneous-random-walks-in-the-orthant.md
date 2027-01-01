# Constrained homogeneous random walks in the orthant

A constrained homogeneous random walk assigns a probability distribution on increments to each face of the nonnegative orthant. The distribution depends only on which coordinates are zero.

For an integer $d\ge 0$ let $\mathbb Z_+^d$ be the set of $d$-dimensional vectors with nonnegative integer entries. For $\Lambda\subseteq\{1,\dots,d\}$ the *face* $\mathbb Z_+^d(\Lambda)$ is the set of $z$ with $z_i>0$ for $i\in\Lambda$ and $z_i=0$ for $i\notin\Lambda$.

A *constrained homogeneous random walk* in $\mathbb Z_+^d$ specifies nonnegative rational probabilities $p(\Lambda,\Delta)$ (each a fraction of integers) for every face $\Lambda$ and increment $\Delta\in\{-1,0,1\}^d$. Each row satisfies $\sum_\Delta p(\Lambda,\Delta)=1$, and $p(\Lambda,\Delta)=0$ whenever $\Delta_i=-1$ for some $i\notin\Lambda$. In dimension zero there is one face and one increment.

## Related topics

- [Markov chain of a constrained walk](constrained-homogeneous-random-walks.md)
- [Deterministic constrained walks](deterministic-constrained-walks.md)

## Sources

- David Gamarnik, "On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks", *Mathematics of Operations Research* 32(2), 2007, pp. 257–265, doi:[10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247); read in arXiv:math/0204268v1 ([arXiv](https://arxiv.org/abs/math/0204268v1)), whose numbering is used here: Section 3 (the model and the deterministic case).
- Bjorn Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, doi:[10.1017/CBO9780511756306.015](https://doi.org/10.1017/CBO9780511756306.015); read in arXiv:1204.0299v2 ([arXiv](https://arxiv.org/abs/1204.0299v2)), Section 11 (Probability: the description of the walk), section numbering of arXiv:1204.0299v2.
