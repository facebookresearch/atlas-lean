# Roberts's weak neutrality lemma

Let $N=\{1,\dots,n\}$ with $n\ge 1$, let $X$ be a set of alternatives with $\lvert X\rvert\ge 3$, and let $F$ be a social welfare functional on the unrestricted domain $\mathcal{U}$ of utility profiles $u\colon X\to\mathbb{R}^N$, with social orderings $R_u=F(u)$ and strict parts $P_u$. Suppose $F$ satisfies independence of irrelevant alternatives, weak Pareto and invariance under common changes of origin. Then there is a unique ordering $R^{\ast}$ of $\mathbb{R}^N$, with strict part $P^{\ast}$ and symmetric part $I^{\ast}$, such that:

1. $R^{\ast}$ is continuous: for every $w\in\mathbb{R}^N$ the sets $\{v : v\,R^{\ast}\,w\}$ and $\{v : w\,R^{\ast}\,v\}$ are closed in $\mathbb{R}^N$;
2. $R^{\ast}$ satisfies weak Pareto: $v_i>w_i$ for every $i\in N$ implies $v\,P^{\ast}\,w$;
3. $R^{\ast}$ is invariant under common changes of origin: $v\,R^{\ast}\,w$ iff $(v_1+a,\dots,v_n+a)\,R^{\ast}\,(w_1+a,\dots,w_n+a)$, for every $a\in\mathbb{R}$;
4. (*weak welfarism*) for every $u\in\mathcal{U}$ and all $x,y\in X$,

    $$u(x)\,P^{\ast}\,u(y)\implies x\,P_u\,y.$$

The implication in part 4 is one-way. When $u(x)\,I^{\ast}\,u(y)$, the lemma says nothing about how $R_u$ ranks $x$ and $y$; in particular it does not say that $P_u$ is determined by the pair $(u(x),u(y))$.

## Remarks

The source's claims beyond the statement above. d'Aspremont and Gevers (2002, Section 3.4, Theorem 3.14) state this result for social welfare functionals on the universal domain, under binary independence, Weak Pareto and $\mathrm{Inv}(a+U_i)$, and prove the uniqueness and invariance clauses; their first remark after the theorem attributes the result to Roberts (1980, Theorem 1), as corrected by Hammond. Hammond (2023, Section 1) restates Roberts's claim (Roberts 1980, p. 428): under unrestricted domain, independence, weak Pareto and a weak continuity condition, there is a continuous welfare function $W$, strictly increasing in all its arguments, with $W(u(y))>W(u(z))\implies y\,P_u\,z$. Hammond stresses that this condition runs in one direction only: a higher value of $W$ guarantees strict social preference, while strict social preference need not come with a higher value of $W$. Hammond (2023, Section 2) gives a counterexample showing that weak continuity is not enough, and (Section 3) proves the claim with weak continuity replaced by *pairwise continuity*. Hammond (2023, Section 3.3) notes that pairwise continuity holds whenever $F$ is invariant under all common shifts $u_i\mapsto u_i+a$.

## Expansion

1. *Strict relation on utility vectors.* Define $v\succ w$ iff there are $u\in\mathcal{U}$ and $x,y\in X$ with $x\,P_u\,y$ and $v\gg u(x)$, $u(y)\gg w$ (Hammond 2023, Definition 1).
2. *Roberts's Lemma 6.* Use the common-shift invariance of $F$ to derive pairwise continuity, then prove Hammond's Lemmas 1 and 2 (Section 3.2): if $v$ is neither $\succ$-above nor $\succ$-below $v^{\ast}$, then no strictly positive shift $v+\gamma$ has the same property.
3. *Continuous representation.* Use Lemma 6 to define $R^{\ast}$ from $\succ$ as in Roberts's argument, show that $R^{\ast}$ is a continuous ordering satisfying weak Pareto, and check weak welfarism directly from the definition of $\succ$ and weak Pareto of $F$.
4. *Invariance of $R^{\ast}$.* Follow the three steps of the proof of Theorem 3.14 in d'Aspremont and Gevers (2002). (i) If $v\,P^{\ast}\,w$, take a profile $u$ and $x,y$ with $u(x)=v$ and $u(y)=w$; weak welfarism gives $x\,P_u\,y$, invariance of $F$ gives $x\,P_{u+a}\,y$, and weak welfarism at $u+a$ rules out $(w+a)\,P^{\ast}\,(v+a)$. (ii) If $v\,I^{\ast}\,w$, approximate $v$ and $w$ from above by strictly dominating sequences; weak Pareto, transitivity, step (i) and continuity of $R^{\ast}$ give $(v+a)\,I^{\ast}\,(w+a)$. (iii) Apply (ii) to the shift by $-a$ to turn (i) into strict preference.
5. *Uniqueness.* If two orderings satisfy parts 1, 2 and 4 and disagree, say $v\,P_1^{\ast}\,w$ and $w\,R_2^{\ast}\,v$, pick $v'$ slightly below $v$ in every coordinate with $v'\,P_1^{\ast}\,w$ (continuity) and $w\,P_2^{\ast}\,v'$ (weak Pareto); a profile realizing $v'$ and $w$ at two alternatives then has opposite strict social preferences, a contradiction.

## Depends on

- [Social welfare functional](social-welfare-functional.md)
- [Interpersonal comparability invariance classes](interpersonal-comparability-invariance-classes.md)

## Sources

- [Claude d'Aspremont and Louis Gevers, *Social welfare functionals and interpersonal comparability*, in K. J. Arrow, A. K. Sen and K. Suzumura (eds.), *Handbook of Social Choice and Welfare* 1, Elsevier, 2002, Chapter 10](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp02a.pdf), Section 3.4: the definition of weak welfarism, Theorem 3.14 with its proof of uniqueness and invariance, and the first remark after it.
- [Peter J. Hammond, *Roberts' weak welfarism theorem: a minor correction*, *Social Choice and Welfare* 60(1–2):121–134, 2023](https://doi.org/10.1007/s00355-021-01334-x), Sections 1–3 (the claim, the counterexample, pairwise continuity, Definition 1 and Lemmas 1–2) and Section 3.3 (invariance implies pairwise continuity).
- Kevin W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, *The Review of Economic Studies* 47(2):421–439, 1980, [doi:10.2307/2297002](https://doi.org/10.2307/2297002), Theorem 1 and Lemma 6 (pp. 427–428) (not read; unverified).
