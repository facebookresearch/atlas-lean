# Thibaux-Jordan theorem: the beta process is the de Finetti measure of the Indian buffet process

Beta processes are conjugate to Bernoulli processes, and integrating out a beta process yields the Indian buffet process, so the beta process is the de Finetti mixing measure of exchangeable feature allocations of this form.

**Theorem (Thibaux–Jordan).** Let $\Omega$ be a Polish space, $c>0$, and $B_0$ a finite diffuse measure on $\Omega$ with mass $\gamma=B_0(\Omega)>0$. Let $B\sim\mathrm{BP}(c,B_0)$ be the completely random measure with Lévy measure $c\,u^{-1}(1-u)^{c-1}du\,B_0(d\omega)$ on $(0,1)\times\Omega$ that is the pure Poisson sum, with no deterministic component or fixed atoms: $B=\sum_ku_k\delta_{\omega_k}$ over the points $(u_k,\omega_k)$ of a Poisson process with that intensity. And, given $B$, let $X_1,X_2,\dots$ be i.i.d. Bernoulli processes with hazard measure $B$. Then:

1. Given $X_1,\dots,X_n$, the posterior of $B$ is a beta process with concentration $c+n$ and base measure

$$
B_n=\frac{c}{c+n}B_0+\frac{1}{c+n}\sum_{i=1}^nX_i .
$$

2. The predictive law of $X_{n+1}$ given $X_1,\dots,X_n$ is the Bernoulli process with hazard $B_n$: it contains each previously seen atom $\omega_k$ with probability $m_k/(c+n)$, where $m_k$ counts the earlier $X_i$ containing $\omega_k$, and a Poisson$\bigl(c\gamma/(c+n)\bigr)$ number of new atoms.
3. The sequence $(X_i)$ is exchangeable, and for $c=1$ the induced feature allocation, after left-ordering, has the one-parameter Indian buffet process law with mass $\gamma$.

Because $(X_i)$ is exchangeable and $B$ is recovered from its empirical frequencies, the beta process plays for the Indian buffet process the role the Dirichlet process plays for the Chinese restaurant process.

## Expansion

Define Bernoulli processes with a hazard measure that is a completely random measure, and the beta process with general concentration. Prove conjugacy by discretizing $\Omega$ and using beta–Bernoulli updating at each atom, together with the Poisson structure of atoms with small weight. Derive the predictive rule by integrating out $B$, and identify, for $c=1$, the law of the left-ordered binary matrix of the first $n$ rows with the Indian buffet lof-class formula.

## Depends on

- [Indian buffet process formula for a lof-class](../indian-buffet-process/lof-prob.md)
- [Hjort's beta process: conjugacy for censored survival data](hjort-beta-process-conjugacy.md)

## Proof depends on

- [Indian buffet process formula for a lof-class](../indian-buffet-process/lof-prob.md)
- [Hjort's beta process: conjugacy for censored survival data](hjort-beta-process-conjugacy.md)

## Sources

- R. Thibaux and M. I. Jordan, *Hierarchical beta processes and the Indian buffet process*, Proceedings of the 11th International Conference on Artificial Intelligence and Statistics, PMLR 2 (2007), 564–571, Sections 3–4, [https://proceedings.mlr.press/v2/thibaux07a.html](https://proceedings.mlr.press/v2/thibaux07a.html).
