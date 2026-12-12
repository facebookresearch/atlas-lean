# Harsanyi's Utilitarian Aggregation Theorem

If society and every individual rank lotteries by expected utility and society respects unanimous indifference, then social utility is an affine combination of individual utilities.

## Statement

Let $C$ be a finite set of outcomes and let $L=\Delta(C)$ be the set of lotteries on $C$, a convex set under mixtures $\alpha p+(1-\alpha)q$ with $\alpha\in[0,1]$. Let $\succsim_0$ (the social preference) and $\succsim_1,\dots,\succsim_n$ (the individual preferences) be preference relations on $L$ that each satisfy the von Neumann–Morgenstern axioms, so that each $\succsim_i$ is represented by an expected utility function

$$U_i(p)=\sum_{c\in C}p(c)\,u_i(c),\qquad i=0,1,\dots,n.$$

Suppose the social preference satisfies *Pareto indifference*: if $p\sim_i q$ for every $i\in\{1,\dots,n\}$, then $p\sim_0 q$. Then there are real numbers $a_1,\dots,a_n$ and $b$ such that

$$U_0(p)=\sum_{i=1}^{n}a_i\,U_i(p)+b\qquad\text{for all }p\in L.$$

Moreover:

1. If $p\succsim_i q$ for every $i\in\{1,\dots,n\}$ implies $p\succsim_0 q$, then the weights can be chosen with $a_i\ge 0$ for all $i$.
2. If in addition $p\succsim_i q$ for every $i\in\{1,\dots,n\}$ together with $p\succ_j q$ for some $j\in\{1,\dots,n\}$ implies $p\succ_0 q$ (strong Pareto), then the weights can be chosen with $a_i>0$ for all $i$.

Thus a social preference that is rational in the expected utility sense and respects unanimous individual indifference is, up to a positive affine transformation, a weighted sum of individual von Neumann–Morgenstern utilities.

## Expansion

1. Represent each preference by its expected utility function $U_i$, which is affine on $L$, using the von Neumann–Morgenstern representation theorem.
2. Define the affine map $T\colon L\to\mathbb{R}^n$ by $T(p)=(U_1(p),\dots,U_n(p))$. Pareto indifference says that $T(p)=T(q)$ implies $U_0(p)=U_0(q)$, so $U_0=g\circ T$ for a function $g$ on the convex set $T(L)$.
3. Show that $g$ is affine on $T(L)$: convex combinations of points of $T(L)$ are images of the corresponding mixtures in $L$, and $U_0$ is affine. Extend $g$ to an affine function $v\mapsto\sum_i a_i v_i+b$ on $\mathbb{R}^n$; this gives the representation.
4. For nonnegative weights, apply a theorem of the alternative (such as Motzkin's transposition theorem) to the difference vectors $T(p)-T(q)$: if no representing weight vector were nonnegative, there would be lotteries $p,q$ with $U_i(p)\ge U_i(q)$ for every $i\ge 1$ and $U_0(p)<U_0(q)$, contradicting the weak Pareto hypothesis.
5. For strictly positive weights under strong Pareto, apply Stiemke's lemma to the same difference vectors in the same way.

## Depends on

- [Von Neumann–Morgenstern Expected Utility Representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Proof depends on

- [Von Neumann–Morgenstern Expected Utility Representation](../../../../Economics/choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Sources

- John C. Harsanyi, "Cardinal Welfare, Individualistic Ethics, and Interpersonal Comparisons of Utility", *Journal of Political Economy* 63(4):309–321, 1955, [doi:10.1086/257678](https://doi.org/10.1086/257678).
