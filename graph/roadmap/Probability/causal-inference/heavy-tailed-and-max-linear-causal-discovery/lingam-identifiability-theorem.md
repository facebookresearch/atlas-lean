# Full causal identifiability of LiNGAM

The observational distribution of a linear non-Gaussian acyclic model $X = B X + \varepsilon$ uniquely determines both the structural weight matrix $B$ and its directed acyclic graph $G$, resolving the permutation and scaling ambiguities of ICA.

Let $X = B X + \varepsilon$ be a $d$-variable LiNGAM whose structural weight matrix $B \in \mathbb{R}^{d \times d}$ is acyclic (permutable to strictly lower-triangular form) and whose disturbances $\varepsilon_1, \dots, \varepsilon_d$ are mutually independent, continuous, all non-Gaussian, with nonzero finite variances.

Let $W = I_d - B$ be the true unmixing matrix, and let $\tilde{W} \in \mathbb{R}^{d \times d}$ be any invertible matrix such that the components of $\tilde{W} X$ are mutually independent. Then:

1. **Unique zero-free diagonal permutation.** There exists a unique permutation matrix $\Pi$ such that every diagonal entry of $\Pi \tilde{W}$ is nonzero.
2. **Unique row normalization.** Scaling each row $i$ of $\Pi \tilde{W}$ by $1 / (\Pi \tilde{W})_{ii}$ yields a matrix $W' = D_{\mathrm{row}}^{-1} \Pi \tilde{W}$ with unit diagonal that equals the true unmixing matrix $W = I_d - B$ identically.
3. **Unique graph and weights.** Consequently, the structural matrix $B = I_d - W'$ and the directed edge set $E = \{(j \to i) : B_{ij} \ne 0\}$ are uniquely identified from the observational law of $X$ alone, without interventional data or faithfulness beyond acyclicity and non-Gaussianity.

## Depends on

- [Linear non-Gaussian acyclic model (LiNGAM)](linear-non-gaussian-acyclic-model.md)
- [Independent component analysis identifiability via Darmois–Skitovich](ica-identifiability-comon-darmois-skitovich.md)

## Proof depends on

- [Linear non-Gaussian acyclic model (LiNGAM)](linear-non-gaussian-acyclic-model.md)
- [Independent component analysis identifiability via Darmois–Skitovich](ica-identifiability-comon-darmois-skitovich.md)
- [Recursive linear structural equations have a unique solution](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)

## Sources

- S. Shimizu, P. O. Hoyer, A. Hyvärinen, and A. Kerminen, *A linear non-Gaussian acyclic model for causal discovery*, Journal of Machine Learning Research 7 (2006), 2003–2030, [JMLR](https://jmlr.org/papers/v7/shimizu06a.html), Section 3, Section 4, and Appendix A (Lemma 1).
- S. Shimizu, T. Inazumi, Y. Sogawa, A. Hyvärinen, Y. Kawahara, T. Washio, P. O. Hoyer, and K. Bollen, *DirectLiNGAM: A direct method for learning a linear non-Gaussian structural equation model*, Journal of Machine Learning Research 12 (2011), 1225–1248, [JMLR](https://jmlr.org/papers/v12/shimizu11a.html), Section 2.2.
