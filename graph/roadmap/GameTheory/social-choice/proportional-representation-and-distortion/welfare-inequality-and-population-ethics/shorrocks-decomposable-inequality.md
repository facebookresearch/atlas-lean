# Shorrocks' additively decomposable inequality measures

The inequality indices that are continuous, symmetric, scale-free, replication-invariant and split exactly into within-group and between-group parts are precisely the positive multiples of the generalized entropy family.

**Setting.** An inequality index is a family $I=(I_n)_{n\ge 2}$, $I_n:\mathbb{R}^n_{>0}\to\mathbb{R}$, that is continuous and twice differentiable, symmetric, scale invariant ($I(\lambda x)=I(x)$ for $\lambda>0$), replication invariant ($I$ unchanged when each income is replicated $k$ times), and nonnegative, with equality to zero exactly at equal distributions. Write $\mu(x)$ for mean income. $I$ is additively decomposable if for every partition of a population into groups $g$ with sizes $n_g\ge 1$, means $\mu_g$ and subvectors $x^g$,

$$
I(x)=\sum_g w_g\, I(x^g)+I(\mu_1\mathbf{1}_{n_1},\dots,\mu_G\mathbf{1}_{n_G}),
$$

where the weights $w_g$ depend only on the group sizes and means, and $I$ of a one-person group is $0$.

**Theorem (Shorrocks 1980).** $I$ satisfies these conditions if and only if $I=k\,GE_c$ for some $k>0$ and $c\in\mathbb{R}$, where for $x\in\mathbb{R}^n_{>0}$ with $\mu=\mu(x)>0$,

$$
GE_c(x)=\begin{cases}\dfrac{1}{n\,c(c-1)}\sum_{i=1}^n\left[\left(\dfrac{x_i}{\mu}\right)^c-1\right], & c\neq 0,1,\\ \dfrac1n\sum_{i=1}^n\log\dfrac{\mu}{x_i}, & c=0,\\ \dfrac1n\sum_{i=1}^n\dfrac{x_i}{\mu}\log\dfrac{x_i}{\mu}, & c=1.\end{cases}
$$

The weights are then $w_g=\frac{n_g}{n}\left(\frac{\mu_g}{\mu}\right)^c$ for groups of at least two people; the weight of a one-person group is not determined, because its index is $0$.

**Conventions.** Incomes are strictly positive, so $\mu>0$ and the logarithms are defined; the denominators $c(c-1)$ vanish only at the separately defined cases $c=0,1$. The case $c=1$ is the Theil index and $c=0$ the mean log deviation.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Use decomposition into groups of at least two people, with replication invariance, to write $I$ as a function of $\tfrac1n\sum_i\phi(x_i/\mu)$ for some function $\phi$. Decomposition into one-person groups alone says nothing, as it reads $I(x)=I(x)$.
- Show that decomposition with arbitrary groups forces a functional equation on $\phi$ whose smooth solutions are power and logarithmic functions.
- Fix normalization by zero at equality and scale invariance to obtain $GE_c$ up to a positive multiple, and identify the weights.

## Sources

- Shorrocks, A. F. (1980). [The Class of Additively Decomposable Inequality Measures](https://doi.org/10.2307/1913126). Econometrica 48, 613.
