# The Nielsen invariant of a basic regular equation

Let $E$ be a basic regular word equation. If $|\operatorname{var}(E)|\le 1$, define $\Upsilon_E=\varnothing$. Otherwise write

$$
E=(x\alpha_1y\alpha_2=y\beta_1x\beta_2),
$$

where $x,y$ are distinct variables and $\alpha_1,\alpha_2,\beta_1,\beta_2$ contain neither $x$ nor $y$. Let $\#$ be a new symbol and put

$$
Z_E=\operatorname{var}(\alpha_1\alpha_2\beta_1\beta_2)\cup\{\#\}.
$$

For $z\in Z_E\setminus\{\#\}$, define $Q_E(z)=(u,v)$ where $uz$ is a factor of the left side of $E$ and $vz$ is a factor of the right side. Define $Q_E(\#)=(u,v)$ where $uy$ is a factor of the left side and $vx$ is a factor of the right side. The **Nielsen invariant** of $E$ is

$$
\Upsilon_E=\{Q_E(z):z\in Z_E\}.
$$

## Depends on

- [Basic quadratic word equations](basic-word-equations.md)

## Proof depends on

None.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Definition 5.1 and Remark 5.2.
