# d'Aspremont–Gevers characterization of leximin

Let $N=\{1,\dots,n\}$ with $n\ge 2$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$. If $F$ satisfies independence of irrelevant alternatives, strong Pareto, anonymity, Hammond equity and invariance under ordinal level comparability, then $F$ is the leximin welfare rule.

## Expansion

1. Apply the welfarism theorem (since strong Pareto implies Pareto indifference) to obtain the social welfare ordering $R^{\ast}$ on $\mathbb{R}^N$.
2. Transfer strong Pareto, anonymity, Hammond equity and ordinal level comparability to $R^{\ast}$: $R^{\ast}$ is strictly monotone ($v\ge w$ with $v\ne w$ implies $v\,P^{\ast}\,w$), invariant under coordinatewise permutations, satisfies Hammond equity (if $v$ and $w$ agree off $\{j,k\}$ and $w_k<v_k<v_j<w_j$, then $v\,R^{\ast}\,w$), and is invariant under applying a common strictly increasing map to all coordinates.
3. For two utility vectors $v,w\in\mathbb{R}^N$ with ordered components $v_{(1)}\le\dots\le v_{(n)}$ and $w_{(1)}\le\dots\le w_{(n)}$, use ordinal level comparability to rescale any finite set of levels, and apply Hammond equity together with strong Pareto and anonymity by induction on the number of individuals whose levels differ to prove that $R^{\ast}$ coincides with the leximin ordering.

## Depends on

- [Social welfare functional](social-welfare-functional.md)
- [Interpersonal comparability invariance classes](interpersonal-comparability-invariance-classes.md)
- [Leximin welfare rule](leximin-welfare-rule.md)

## Proof depends on

- [Welfarism theorem (strong neutrality)](welfarism-strong-neutrality-theorem.md)

## Sources

- Claude d'Aspremont and Louis Gevers, "Equity and the Informational Basis of Collective Choice", *The Review of Economic Studies* 44(2):199–209, 1977, [doi:10.2307/2297061](https://doi.org/10.2307/2297061).
- Peter J. Hammond, "Equity, Arrow's Conditions, and Rawls' Difference Principle", *Econometrica* 44(4):793–804, 1976, [doi:10.2307/1913445](https://doi.org/10.2307/1913445).
