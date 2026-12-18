# d'Aspremont–Gevers characterization of leximin

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$. If $F$ satisfies independence of irrelevant alternatives, strong Pareto, anonymity, Hammond equity and invariance under ordinal level comparability, then $F$ is the leximin welfare rule.

## Expansion

1. Apply the welfarism theorem (since strong Pareto implies Pareto indifference) to obtain the social welfare ordering $R^{\ast}$ on $\mathbb{R}^N$.
2. Transfer strong Pareto, anonymity, Hammond equity and ordinal level comparability to $R^{\ast}$: $R^{\ast}$ is strictly monotone ($v\ge w$ with $v\ne w$ implies $v\,P^{\ast}\,w$), invariant under coordinatewise permutations, satisfies Hammond equity (if $v$ and $w$ agree off $\{j,k\}$ and $w_k<v_k<v_j<w_j$, then $v\,R^{\ast}\,w$), and is invariant under applying a common strictly increasing map to all coordinates.
3. Apply Theorem 5.6 of d'Aspremont and Gevers (2002): a strictly monotone, permutation-invariant ordering of $\mathbb{R}^N$ satisfying Hammond equity is the leximin ordering. Its proof extends Hammond equity from conflicts between two individuals to conflicts among more and more individuals, using strong Pareto and anonymity.
4. Recover $F$ from $R^{\ast}$ by formal welfarism, so that $F$ is the leximin welfare rule.

## Depends on

- [Social welfare functional](social-welfare-functional.md)
- [Interpersonal comparability invariance classes](interpersonal-comparability-invariance-classes.md)
- [Leximin welfare rule](leximin-welfare-rule.md)

## Proof depends on

- [Welfarism theorem (strong neutrality)](welfarism-strong-neutrality-theorem.md)

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 3.3, Theorem 3.7 (welfarism), Section 3.5 (Hammond's equity$^{\ast}$ principle) and Section 5.2, Theorem 5.6: an SWO is the formally welfarist associate of the leximin principle iff it satisfies Strict Pareto$^{\ast}$, Anonymity$^{\ast}$ and Hammond's equity$^{\ast}$ principle. Theorem 5.6 needs no invariance axiom, so the ordinal level comparability hypothesis here is not used by step 3; the transfer to functionals uses formal welfarism (steps 1–2).
- Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective Choice*, *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061) (not read; unverified).
- Peter J. Hammond, *Equity, Arrow's Conditions, and Rawls' Difference Principle*, *Econometrica* 44(4):793–804, 1976, [doi:10.2307/1913445](https://doi.org/10.2307/1913445) (not read; unverified).
