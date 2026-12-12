# Doob's posterior consistency theorem

For a measurable identifiable model on standard Borel spaces, the posterior concentrates at the true parameter for almost every parameter drawn from the prior.

**Theorem (Doob).** Let $\Theta$ and $\mathcal{X}$ be standard Borel spaces, fix a Polish topology on $\Theta$ generating its Borel $\sigma$-field, let $\theta\mapsto P_\theta$ be a measurable and injective map from $\Theta$ into the probability measures on $\mathcal{X}$, and let $\Pi$ be a probability measure on $\Theta$. Let $\theta\sim\Pi$ and, given $\theta$, let $X_1,X_2,\dots$ be i.i.d. with law $P_\theta$; write $\Pi(\cdot\mid X_1,\dots,X_n)$ for a regular version of the posterior. Then there is a Borel set $\Theta_0\subseteq\Theta$ with $\Pi(\Theta_0)=1$ such that for every $\theta_0\in\Theta_0$,

$$
\Pi(\cdot\mid X_1,\dots,X_n)\ \Longrightarrow\ \delta_{\theta_0}\qquad P_{\theta_0}^{\infty}\text{-almost surely},
$$

where $\Longrightarrow$ denotes weak convergence of probability measures on $\Theta$ for the fixed Polish topology.

The theorem gives no conclusion at the exceptional truths; they form a $\Pi$-null set, which may be large in a topological sense; see Freedman's genericity theorem in this folder.

## Expansion

Introduce regular conditional distributions on standard Borel spaces and the joint law of $(\theta,X_1,X_2,\dots)$. Show that injectivity makes $\theta$ measurable with respect to the tail of the observations: there is a measurable $f$ with $f(X_1,X_2,\dots)=\theta$ almost surely, for instance via empirical frequencies of a countable generating family. Apply Lévy's upward martingale convergence theorem to $E[h(\theta)\mid X_1,\dots,X_n]$ for $h$ in a countable convergence-determining class, and convert joint almost-sure convergence into a statement holding for $\Pi$-almost every $\theta_0$ by Fubini.

## Depends on

- [Existence of regular conditional distributions (kernel form)](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Lévy's upward theorem](../../martingales/levy-s-upward-theorem/levy-upward-theorem.md)

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Section 10.4 (Doob's consistency theorem), <https://doi.org/10.1017/CBO9780511802256>.
- S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*, Cambridge University Press (2017), Chapter 6, Section 6.2, <https://doi.org/10.1017/9781139029834>.
