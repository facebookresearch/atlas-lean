# Costa concavity of entropy power

Adding independent Gaussian noise of variance t to a random vector makes its entropy power a concave function of t, a strengthening of the entropy power inequality.

**Theorem (Costa, 1985).** Let $X$ be a random vector in $\mathbb{R}^n$ with finite second moment, and let $Z \sim \mathcal{N}(0, I_n)$ be independent of $X$. Then the function

$$
t \mapsto N(X + \sqrt{t}\, Z) = \frac{1}{2\pi e} \exp\Bigl(\frac{2}{n} h(X + \sqrt{t}\, Z)\Bigr)
$$

is concave on $(0, \infty)$ (and on $[0, \infty)$ when $X$ has a density with finite differential entropy). Equivalently, for such $X$, $N(X + \sqrt{t}Z) \ge (1 - t)N(X) + t N(X + Z)$ for $t \in [0, 1]$.

## Expansion

By de Bruijn's identity, $\frac{d}{dt}N(X_t) = \frac{1}{n}N(X_t) J(X_t)$ with $X_t = X + \sqrt{t}Z$, so concavity reduces to an inequality between $J(X_t)^2$ and the derivative of $J(X_t)$, i.e. to $\frac{d}{dt}J(X_t) \le -J(X_t)^2/n$. Costa proves this by expressing $\frac{d}{dt}J$ through the heat equation as an integral involving the Hessian of $\log$ of the density and applying a Cauchy–Schwarz inequality to the matrix of second derivatives.

Key unstated prerequisites needed before this node is ready for formalization:

- De Bruijn's identity and the heat equation for Gaussian smoothing.
- Fisher information matrix and second derivatives of log-densities.

## Depends on

- [Shannon–Stam entropy power inequality](shannon-stam-entropy-power-inequality.md)

## Proof depends on

- [Shannon–Stam entropy power inequality](shannon-stam-entropy-power-inequality.md)
- [de Bruijn identity](de-bruijn-identity.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Sources

- M. H. M. Costa, "A new entropy power inequality", *IEEE Transactions on Information Theory* 31(6) (1985), 751–760, [doi:10.1109/TIT.1985.1057105](https://doi.org/10.1109/TIT.1985.1057105) (main theorem).
