# Linear non-Gaussian acyclic model (LiNGAM)

A linear non-Gaussian acyclic model (LiNGAM) is a recursive linear structural causal model $X = B X + \varepsilon$ on a finite DAG whose mutually independent continuous disturbances are all non-Gaussian, breaking the Markov-equivalence symmetry of Gaussian linear models.

Let $d \ge 1$, let $G = (V, E)$ be a directed acyclic graph on $V = \{1, \dots, d\}$, and let $\pi : V \to V$ be a causal topological ordering of $G$ so that $(j \to i) \in E$ implies $\pi(j) < \pi(i)$. A random vector $X = (X_1, \dots, X_d)^\top$ follows a **linear non-Gaussian acyclic model (LiNGAM)** over $G$ if

$$
X = B X + \varepsilon,
$$

where:

1. $B = (B_{ij}) \in \mathbb{R}^{d \times d}$ is a weighted adjacency matrix supported on $E$ ($B_{ij} \ne 0 \iff (j \to i) \in E$), so that permuting rows and columns by $\pi$ yields a strictly lower-triangular matrix $P_\pi B P_\pi^\top$;
2. $\varepsilon = (\varepsilon_1, \dots, \varepsilon_d)^\top$ has mutually independent, continuous, non-Gaussian real components with nonzero finite variances (every $\varepsilon_j$ is non-Gaussian).

Because $P_\pi B P_\pi^\top$ is strictly lower triangular, $I_d - B$ is invertible with $\det(I_d - B) = 1$, and $X$ has the unique reduced-form mixing representation

$$
X = A \varepsilon, \qquad A = (I_d - B)^{-1},
$$

with unmixing matrix $W = A^{-1} = I_d - B$ whose diagonal entries all equal $1$.

## Depends on

- [Solution of linear structural equations](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/solve.md)
- [Recursive linear structural equations have a unique solution](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Solution of linear structural equations](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/solve.md)
- [Recursive linear structural equations have a unique solution](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)

## Sources

- S. Shimizu, P. O. Hoyer, A. Hyvärinen, and A. Kerminen, *A linear non-Gaussian acyclic model for causal discovery*, Journal of Machine Learning Research 7 (2006), 2003–2030, [JMLR](https://jmlr.org/papers/v7/shimizu06a.html), Section 2.
- S. Shimizu, T. Inazumi, Y. Sogawa, A. Hyvärinen, Y. Kawahara, T. Washio, P. O. Hoyer, and K. Bollen, *DirectLiNGAM: A direct method for learning a linear non-Gaussian structural equation model*, Journal of Machine Learning Research 12 (2011), 1225–1248, [JMLR](https://jmlr.org/papers/v12/shimizu11a.html), Section 2.
