# Kolmogorov–Chentsov tightness for continuous real paths

The following tightness criterion is attributed to Karatzas and Shreve and to Billingsley (not read; unverified).

Let $T>0$. For every integer $n\ge 1$, consider a real process $X^n$ with continuous
paths on $[0,T]$. Write $\mu_n$ for its Borel probability law on $C([0,T],\mathbb R)$
with the uniform norm and $\mathbb E_n$ for expectation for this process.

Assume that the distributions of the initial values $X^n_0$ form a tight family on
$\mathbb R$. Suppose also that there are real constants $\alpha,\beta,C>0$ such that
for every $n\ge 1$ and all $s,t\in[0,T]$,

$$\mathbb E_n\bigl[|X^n_t-X^n_s|^\alpha\bigr]\le C|t-s|^{1+\beta}.$$

Then the path laws $(\mu_n)_{n\ge 1}$ are tight: for every $\varepsilon>0$ there is a
single compact set $K\subseteq C([0,T],\mathbb R)$ with $\mu_n(K)\ge 1-\varepsilon$
for all $n\ge 1$.

## Depends on

- [Tight family of probability measures](../tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Uniform control of the modulus of continuity from increment moments](uniform-modulus-from-increment-moments.md)
- [Tightness in `C([0,1])` from tight initial values and a modulus of continuity](../tightness-in-c-0-1-from-a-modulus-of-continuity/is-tight-measure-set-of-modulus-of-is-ti.md)

For the unit-interval criterion, take the coordinate paths on the product of the
path laws, so that all paths live on one probability space. The isometry
$x\mapsto (u\mapsto x(Tu))$ preserves starting values and takes the modulus at
scale $T\delta$ to the modulus at scale $\delta$. The uniform estimate therefore
gives the required probability bound for every index. The inverse isometry takes
the resulting compact sets back to compact sets of the same mass on $[0,T]$.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Chapter 2, Section 4 (not read; unverified).
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 2 (not read; unverified).
