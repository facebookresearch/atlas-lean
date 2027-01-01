# Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution

Maximizing the likelihood over all mixing distributions gives an estimator of the mixing distribution that is consistent in the weak topology under identifiability and mild continuity conditions.

**Theorem (Kiefer–Wolfowitz).** Let $\bar\Theta$ be a compact metric space containing $\Theta$ as a subset, $\mu$ a $\sigma$-finite measure on $\mathcal{X}$, and $f(x\mid\theta)\ge0$, $\theta\in\bar\Theta$, measurable in $(x,\theta)$ with $\int f(x\mid\theta)\mu(dx)\le1$ for all $\theta\in\bar\Theta$ and $=1$ for $\theta\in\Theta$. For a probability measure $G$ on $\bar\Theta$ let $f_G(x)=\int f(x\mid\theta)G(d\theta)$. Let $X_1,X_2,\dots$ be i.i.d. with density $f_{G_0}$, $G_0(\Theta)=1$. Assume:

1. for $\mu$-almost every $x$, $\theta\mapsto f(x\mid\theta)$ is continuous on $\bar\Theta$;
2. (identifiability on the compactification) if $G$ is a probability measure on $\bar\Theta$ with $f_G=f_{G_0}$ $\mu$-almost everywhere, then $G=G_0$;
3. $E_{G_0}\bigl[\log^+\bigl(\sup_{\theta\in\bar\Theta}f(X\mid\theta)/f_{G_0}(X)\bigr)\bigr]<\infty$.

Then any measurable choice $\hat G_n$ of maximizers of $G\mapsto\sum_{i\le n}\log f_G(X_i)$ over probability measures on $\bar\Theta$ (maximizers exist by compactness and continuity) satisfies $\hat G_n\to G_0$ weakly, as probability measures on $\bar\Theta$, almost surely.

Identifiability on $\Theta$ alone does not suffice: on the positive integers with $f(\cdot\mid1)=\delta_0$, $f(\cdot\mid k)=(1-1/k)\delta_0+(1/k)\delta_k$ for $k\ge2$ and the limit $f(\cdot\mid\infty)=\delta_0$, the point mass at $\infty$ maximizes the likelihood of every all-zero sample when $G_0=\delta_1$. Condition 2 excludes such extensions.

## Expansion

Equip the probability measures on $\bar\Theta$ with the weak topology, which is compact and metrizable, and show that $G\mapsto f_G(x)$ is continuous for almost every $x$ by condition 1 and boundedness of continuous functions on the compact $\bar\Theta$. By Jensen's inequality, $\int f_G\le1$ and condition 2, $E_{G_0}\log(f_G/f_{G_0})<0$ for every $G\ne G_0$. Using condition 3 and monotone convergence, show that for each $G\ne G_0$ there is a weak neighbourhood $U$ with $E_{G_0}\log(\sup_{G'\in U}f_{G'}/f_{G_0})<0$, cover the complement of any neighbourhood of $G_0$ by finitely many such sets, and conclude by the strong law of large numbers, as in Wald's consistency proof.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Kiefer and J. Wolfowitz, *Consistency of the maximum likelihood estimator in the presence of infinitely many incidental parameters*, Annals of Mathematical Statistics 27(4) (1956), 887–906, Theorem 2, <https://doi.org/10.1214/aoms/1177728066>.
