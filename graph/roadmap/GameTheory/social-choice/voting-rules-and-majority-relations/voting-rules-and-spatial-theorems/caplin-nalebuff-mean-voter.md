# Caplin-Nalebuff mean voter theorem

When preferences are linear in a multidimensional voter type and the type density is suitably concave, the ideal policy of the mean voter is undefeated under any supermajority rule requiring more than a fraction below 1-1/e.

**Setting.** Voter types $a\in\mathbb{R}^n$, $n\ge 1$, are distributed with a density $f$ whose support is convex with nonempty interior and whose mean $\bar a$ is finite. Policies $x$ lie in a set $X$, and a type-$a$ voter has utility

$$
U(x;a)=\sum_{j=1}^n a_j\,p_j(x)+t(x)
$$

for fixed functions $p_j,t:X\to\mathbb{R}$. Assume the density $f$ is log-concave. Let $x^*$ maximize $U(\cdot\,;\bar a)$ on $X$.

**Theorem (mean-voter bound, log-concave case).** For every $y\in X$, the mass of voters who strictly prefer $y$ to $x^*$ is at most $1-1/e$. Thus $x^*$ is undefeated under every inclusive quota strictly larger than $1-1/e$, in particular under a $64$ percent rule.

**Conventions.** The set of types preferring $y$ is an open half-space in type space not containing $\bar a$, because $U(\cdot;a)$ is affine in $a$ and $x^*$ is optimal for $\bar a$. The bound is a Grunbaum-type inequality for half-spaces avoiding the mean of a $\left(-\tfrac{1}{n+1}\right)$-concave density.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Reduce the claim to bounding the mass of an open half-space that misses the mean of the type distribution.
- Use the Prekopa-Borell inequality for $\rho$-concave densities to show that the marginal along the half-space normal inherits concavity.
- Optimize the one-dimensional bound, with extremal case a cone-shaped distribution, to obtain $1-(n/(n+1))^n$.

## Sources

- Caplin, A., Nalebuff, B. (1991). [Aggregation and Social Choice: A Mean Voter Theorem](https://doi.org/10.2307/2938238). Econometrica 59, 1.
