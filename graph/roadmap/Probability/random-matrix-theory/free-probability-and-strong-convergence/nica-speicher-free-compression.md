# Nica-Speicher free compression and free convolution powers

Compressing a self-adjoint variable by a free projection of trace t rescales its free cumulants by t^{n-1}, so free convolution powers exist for every real exponent at least one.

**Theorem (Nica and Speicher).** Let $(\mathcal A,\tau)$ be a tracial $C^*$-probability space, let $a=a^*\in\mathcal A$ have distribution $\mu$ with free cumulants $(\kappa_n(a))_{n\ge1}$, and let $p\in\mathcal A$ be a projection with $\tau(p)=t\in(0,1]$, free from $a$. In the compressed space $(p\mathcal Ap,\tau_t)$ with $\tau_t=t^{-1}\tau|_{p\mathcal Ap}$, the element $pap$ has free cumulants

$$
\kappa_n^{(t)}(pap)=t^{\,n-1}\kappa_n(a),\qquad n\ge1 .
$$

Consequently the distribution of $pap$ in $(p\mathcal Ap,\tau_t)$ is the dilation by $t$ of $\mu^{\boxplus(1/t)}$, and for every real $s\ge1$ there is a probability measure $\mu^{\boxplus s}$ whose free cumulants are $s\,\kappa_n(\mu)$, with $\mu^{\boxplus s}\boxplus\mu^{\boxplus r}=\mu^{\boxplus(s+r)}$.

## Expansion

Moments of $pap$ in the compressed space are $t^{-1}\tau((pa)^np)$; by freeness of $a$ and $p$, these are computed with the moment-cumulant formula for free products, in which mixed cumulants vanish and the cumulants of $p$ (a Bernoulli law with parameter $t$) combine through the Kreweras complement to give $t^{n-1}\kappa_n(a)$. Realizing a free projection of trace $1/s$ next to any $\mu$ in a free product then shows $\mu^{\boxplus s}$ is a positive measure. Pages needed: the moment-cumulant formula, the Kreweras complement and free cumulants of products of free variables.

## Depends on

- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)
- [Free cumulants of a moment sequence](../../high-dimensional-probability/free-probability/free-cumulant.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)

## Proof depends on

- [Free random variables](../../high-dimensional-probability/free-probability/are-free.md)
- [Free cumulants of a moment sequence](../../high-dimensional-probability/free-probability/free-cumulant.md)
- [Free additive convolution and additivity of the analytic $R$-transform](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/free-additive-convolution-and-r-transform-additivity.md)
- [Moment-cumulant formula](../../high-dimensional-probability/free-probability/moment-eq-sum-noncrossing-prod-free-cumu.md)

## Sources

- A. Nica and R. Speicher, On the multiplication of free N-tuples of noncommutative random variables, American Journal of Mathematics 118(4) (1996), 799-837, main theorem, <https://doi.org/10.1353/ajm.1996.0034>
- A. Nica and R. Speicher, Lectures on the Combinatorics of Free Probability, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), Lecture 14, <https://doi.org/10.1017/CBO9780511735127>
