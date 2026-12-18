# d'Aspremont–Gevers characterization of utilitarianism

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$. If $F$ satisfies independence of irrelevant alternatives, strong Pareto, anonymity and invariance under cardinal unit comparability, then $F$ is the utilitarian welfare rule.

## Expansion

1. Apply the welfarism theorem (since strong Pareto implies Pareto indifference) to obtain the social welfare ordering $R^{\ast}$ on $\mathbb{R}^N$.
2. Transfer strong Pareto, anonymity and cardinal unit comparability to $R^{\ast}$: $R^{\ast}$ is strictly monotone, permutation-invariant, and satisfies $v\,R^{\ast}\,w\iff (v-w)\,R^{\ast}\,0$.
3. Let $D=\{d\in\mathbb{R}^N : d\,R^{\ast}\,0\}$. Show that $D$ is closed under addition and positive scaling; for any $d$ with $\sum_{i\in N} d_i=0$, summing the cyclic permutations of $d$ and applying anonymity and transitivity gives $d\,I^{\ast}\,0$.
4. Decompose an arbitrary $d\in\mathbb{R}^N$ as a zero-sum vector plus $\tfrac{1}{n}(\sum_{i\in N} d_i)(1,\dots,1)$ and apply strong Pareto to conclude $d\,R^{\ast}\,0\iff\sum_{i\in N} d_i\ge 0$.

## Depends on

- [Social welfare functional](social-welfare-functional.md)
- [Interpersonal comparability invariance classes](interpersonal-comparability-invariance-classes.md)
- [Utilitarian welfare rule](utilitarian-welfare-rule.md)

## Proof depends on

- [Welfarism theorem (strong neutrality)](welfarism-strong-neutrality-theorem.md)

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 3.3, Theorem 3.7 (welfarism), Section 3.4 (Strong Pareto implies Pareto indifference) and Section 4.1, Theorem 4.4 (*pure utilitarianism*: an SWO is purely utilitarian iff it satisfies Weak Pareto$^{\ast}$, Anonymity$^{\ast}$ and $\mathrm{Inv}^{\ast}(a_i+bu_i)$, by Milnor's argument). The theorem is stated for orderings of $\mathbb{R}^N$; its transfer to functionals uses formal welfarism (steps 1–2).
- Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective Choice*, *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061) (not read; unverified).
