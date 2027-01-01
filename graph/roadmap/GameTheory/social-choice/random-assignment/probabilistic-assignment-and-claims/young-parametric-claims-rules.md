# Young's parametric claims rules

A division rule for claims problems with variable populations is symmetric, continuous and consistent exactly when it is parametric: awards are a common monotone function of each claim and a single parameter.

**Setting.** Division rules on the variable-population domain of [claims problems](claims-problem-and-rule.md), with equal treatment of equals, continuity and consistency as defined there. A rule $R$ is parametric if there are an interval $[\alpha,\beta]\subseteq[-\infty,\infty]$ and a continuous $f:\mathbb{R}_{+}\times[\alpha,\beta]\to\mathbb{R}_{+}$, nondecreasing in its second argument, with $f(c,\alpha)=0$ and $f(c,\beta)=c$ for all $c\ge0$, such that for every problem $(c,E)$

$$
R_i(c,E)=f(c_i,\lambda)\quad\text{for all } i,\qquad\text{where } \lambda \text{ solves } \sum_{j}f(c_j,\lambda)=E.
$$

**Theorem (Young 1987).** A division rule is symmetric, continuous and consistent if and only if it is parametric.

**Examples.** Proportional: $f(c,\lambda)=\lambda c$ on $[0,1]$. Constrained equal awards: $f(c,\lambda)=\min\{c,\lambda\}$ on $[0,\infty]$. Constrained equal losses: $f(c,\lambda)=\max\{c-1/\lambda,0\}$ on $[0,\infty]$, with $1/0=\infty$ and $1/\infty=0$.

## Expansion

- Parametric rules are symmetric, continuous and consistent: subgroups use the same $\lambda$.
- Conversely, consistency with continuity yields converse consistency (an elevator-type lemma), so the rule is determined by its two-claimant restriction.
- Fix a reference claim path and define $f(c,\lambda)$ as the award to a claimant with claim $c$ facing a reference claimant whose award indexes $\lambda$; consistency makes this independent of the population. The reference award can stay constant while other awards change, so the index has to be refined on such stretches; it is not literally an invertible parameter.

## Depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Proof depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Sources

- H. P. Young, On dividing an amount according to individual claims or liabilities, Mathematics of Operations Research 12 (1987), 398–414: [doi:10.1287/moor.12.3.398](https://doi.org/10.1287/moor.12.3.398).
