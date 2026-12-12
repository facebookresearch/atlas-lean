# Stability of an orthant walk from a given point

Let $Q$ be a constrained homogeneous random walk in $\mathbb N^d$, where $d\ge0$, and fix a starting point $a\in\mathbb N^d$. Write $\mathbb P_a$ for the law of the walk started at $Q(0)=a$. In Poonen's formulation the walk is **stable from $a$** if there exists a finite $C>0$ such that

$$
\mathbb P_a\!\left(\sum_{i=1}^d Q_i(t)<C\ \text{for infinitely many integers }t\ge0\right)=1.
$$

The same $C$ is used for all the trajectories in this event. There is no expected hitting-time condition in this definition.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks.md)
- [Path laws of a constrained homogeneous random walk](../orthant-random-walk-path-law-wanted.md)

## Proof depends on

None.

## Sources

- B. Poonen, “Undecidable problems: a sampler,” in *Interpreting Gödel: Critical Essays*, Cambridge University Press (2014), 211–241, [doi:10.1017/CBO9780511756306.015](https://doi.org/10.1017/CBO9780511756306.015). [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), §11, the definition preceding “Stability of random walks.”
- D. Gamarnik, “On the undecidability of computing stationary distributions and large deviation rates for constrained random walks,” *Mathematics of Operations Research* 32 (2007), 257–265, [doi:10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247). [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §3, the sum-of-coordinates norm.
