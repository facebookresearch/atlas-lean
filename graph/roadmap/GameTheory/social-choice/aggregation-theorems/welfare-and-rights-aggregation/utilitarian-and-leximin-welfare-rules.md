# Utilitarian and leximin welfare rules

Let $N=\{1,\dots,n\}$ and let $F$ be a social welfare functional on a domain $\mathcal{D}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$, strict parts $P_u$ and symmetric parts $I_u$. The functional is *utilitarian* if, for every $u\in\mathcal{D}$ and all $x,y\in X$,

$$x\,R_u\,y\iff\sum_{i\in N}u_i(x)\ge\sum_{i\in N}u_i(y).$$

For $v\in\mathbb{R}^N$ let $v_{(1)}\le\dots\le v_{(n)}$ be its components listed in nondecreasing order. The functional is *leximin* if, for every $u\in\mathcal{D}$ and all $x,y\in X$, $x\,P_u\,y$ exactly when there is $k$ with $u(x)_{(i)}=u(y)_{(i)}$ for all $i<k$ and $u(x)_{(k)}>u(y)_{(k)}$, and $x\,I_u\,y$ exactly when $u(x)_{(i)}=u(y)_{(i)}$ for all $i$.

## Depends on

- [Social welfare functional](social-welfare-functional.md)

## Sources

- Claude d'Aspremont and Louis Gevers, "Equity and the Informational Basis of Collective Choice", *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061).
