# Markov chain of a constrained walk

Constrained homogeneous random walks are Markov chains on the lattice points of the nonnegative orthant. Each coordinate changes by at most one, and the distribution of the step depends only on which coordinates are currently zero.

For an integer $d\ge 0$, take a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) with rational probabilities $p(\Lambda,\Delta)$ and any initial state $a\in\mathbb Z_+^d$. Its discrete-time Markov chain $Q(t)$, $t=0,1,2,\dots$, starts at $Q(0)=a$. It has no atomic propositions and labels every state by the empty set.

From $Q(t)=z$, take $\Lambda=\{i:z_i>0\}$. Sample $\Delta\in\{-1,0,1\}^d$ with probability $p(\Lambda,\Delta)$ and add it to $z$. The coordinatewise convention is

$$
Q_i(t+1)=\max\{0,z_i+\Delta_i\}.
$$

The boundary condition assigns probability zero to increments with any negative destination coordinate. In dimension zero the only state is the empty vector.

## Related topics

- [Transition probabilities by signed addition](../transition-apply.md)
- [Mass of a prescribed increment](../transition-apply-of-step.md)

## Sources

- David Gamarnik, "On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks", *Mathematics of Operations Research* 32(2), 2007, pp. 257–265, doi:[10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247); read in arXiv:math/0204268v1 ([arXiv](https://arxiv.org/abs/math/0204268v1)), whose numbering is used here: Section 3 (the model and the deterministic case).
- Bjorn Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, doi:[10.1017/CBO9780511756306.015](https://doi.org/10.1017/CBO9780511756306.015); read in arXiv:1204.0299v2 ([arXiv](https://arxiv.org/abs/1204.0299v2)), Section 11 (Probability: the description of the walk), section numbering of arXiv:1204.0299v2.
