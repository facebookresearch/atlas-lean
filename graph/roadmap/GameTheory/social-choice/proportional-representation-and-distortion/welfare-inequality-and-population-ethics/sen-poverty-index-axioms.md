# Sen's ordinal poverty index

Weighting each poor person's income shortfall by her rank among the poor, and normalizing so that equal poor incomes give headcount times income gap, yields Sen's index, which combines headcount, average gap and inequality among the poor.

**Setting.** A population of $n\ge1$ people has nonnegative incomes $0\le y_1\le y_2\le\dots\le y_n$ and a poverty line $z>0$. The poor are those with $y_i<z$; let $q\ge 1$ be their number, $H=q/n$ the headcount ratio, $\mu_p$ their mean income, $I=(z-\mu_p)/z$ the income-gap ratio, and $G_p$ the Gini coefficient of the poor incomes, $G_p=\frac{1}{2q^2\mu_p}\sum_{i,j\le q}|y_i-y_j|$ when $\mu_p>0$. Axioms:

- Weighted gaps: $P=A\sum_{i\le q}(z-y_i)\,v_i$ for a normalizing constant $A>0$ and weights $v_i$.
- Ranked relative deprivation: $v_i=q+1-i$, the number of positions from $i$ up to $q$ in the ranking of the poor. With ties this counts positions in the fixed order, not all poor people whose income is at least $y_i$.
- Normalization: if all poor have the same income, then $P=H\,I$.

**Theorem (Sen 1976).** These axioms determine

$$
P=\frac{2}{(q+1)\,n\,z}\sum_{i=1}^{q}(z-y_i)(q+1-i)=H\left[I+(1-I)\,G_p\,\frac{q}{q+1}\right],
$$

so that $P\to H\big[I+(1-I)G_p\big]$ as the number of poor grows.

**Conventions.** If $q=0$ we set $P=0$. Ties in income are ranked in a fixed order, which does not affect $P$. If $\mu_p=0$ then $I=1$ and the inequality term vanishes, so $G_p$ needs no definition there. $P$ lies in $[0,1]$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Apply normalization to an equal-income poor population to compute $A=\frac{2}{(q+1)nz}$, using $\sum_{i\le q}(q+1-i)=\frac{q(q+1)}{2}$.
- If $\mu_p=0$, all poor incomes are zero and both forms equal $H$. If $\mu_p>0$, expand $\sum_i (q+1-i)y_i$ using the rank form of the Gini coefficient, $G_p=1+\frac1q-\frac{2}{q^2\mu_p}\sum_i(q+1-i)y_i$.
- Substitute and simplify to obtain the closed form and its large-$q$ limit.

## Sources

- Sen, A. (1976). [Poverty: An Ordinal Approach to Measurement](https://doi.org/10.2307/1912718). Econometrica 44, 219.
