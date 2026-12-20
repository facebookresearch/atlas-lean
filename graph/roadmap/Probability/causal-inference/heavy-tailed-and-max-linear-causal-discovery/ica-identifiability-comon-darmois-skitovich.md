# Independent component analysis identifiability via Darmois–Skitovich

In a square linear mixing model $X = A \varepsilon$ with invertible mixing matrix $A$ and mutually independent non-degenerate sources $\varepsilon_1, \dots, \varepsilon_d$ of which at most one is Gaussian, $A$ is uniquely identified from the law of $X$ up to column permutation and nonzero scaling.

Let $d \ge 1$, let $A \in \mathbb{R}^{d \times d}$ be an invertible deterministic matrix, and let $\varepsilon = (\varepsilon_1, \dots, \varepsilon_d)^\top$ be a random vector with mutually independent, non-degenerate real components (none almost surely constant), such that at most one component $\varepsilon_j$ has a Gaussian distribution. Define the observed vector $X = A \varepsilon$.

Suppose $\tilde{A} \in \mathbb{R}^{d \times d}$ is another invertible matrix and $\tilde{\varepsilon} = (\tilde{\varepsilon}_1, \dots, \tilde{\varepsilon}_d)^\top$ is a random vector with mutually independent real components such that $\tilde{A} \tilde{\varepsilon}$ has the same distribution as $X$. Then there exist a $d \times d$ permutation matrix $\Pi$ and an invertible diagonal matrix $D = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$ ($\lambda_j \ne 0$ for all $j$) such that

$$
\tilde{A} = A \Pi D.
$$

Equivalently, any unmixing matrix $\tilde{W} = \tilde{A}^{-1}$ rendering the components of $\tilde{W} X$ mutually independent satisfies $\tilde{W} = D^{-1} \Pi^\top A^{-1}$. The hypothesis that at most one source is Gaussian is sharp: if two sources are independent standard normal, any orthogonal rotation of those two coordinates preserves independence and the joint law of $X$.

## Depends on

- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Darmois–Skitovich theorem for independent linear forms](darmois-skitovich-theorem.md)

## Proof depends on

- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Darmois–Skitovich theorem for independent linear forms](darmois-skitovich-theorem.md)

## Sources

- P. Comon, *Independent component analysis, a new concept?*, Signal Processing 36 (1994), 287–314, [DOI:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9), Section 2, p. 294: Theorem 11, for an orthogonal matrix $C$ and a vector with independent components of which at most one is Gaussian and none has a density reduced to a point mass (pairwise independence of the components of $Cx$, their mutual independence, and $C$ being a diagonal matrix times a permutation are equivalent), and Corollary 13 (identifiability), the corresponding statement for the noiseless model, for vectors with finite second moments satisfying the requirements of Theorem 11.
- J. Eriksson and V. Koivunen, *Identifiability, separability, and uniqueness of linear ICA models*, IEEE Signal Processing Letters 11 (2004), 601–604, [DOI:10.1109/LSP.2004.830118](https://doi.org/10.1109/LSP.2004.830118), Theorem 1.
