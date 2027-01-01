# Hammond equity characterization of leximin

Among social welfare functionals using only ordinal, level-comparable utility information, leximin is the unique one satisfying Arrow's conditions, strong Pareto, anonymity and Hammond's equity axiom favoring the worse-off.

**Setting.** Let $X$ be a set of social states with $|X|\ge 3$ and $N=\{1,\dots,n\}$, $n\ge 2$. A utility profile is $U=(u_1,\dots,u_n)$ with $u_i:X\to\mathbb{R}$, and $U(x)=(u_1(x),\dots,u_n(x))$. A social welfare functional $F$ assigns to every profile (unrestricted domain) a complete preorder $R_U$ on $X$. Axioms:

- Strong Pareto: $U(x)\ge U(y)$ coordinatewise implies $x\,R_U\,y$, strictly if moreover $U(x)\neq U(y)$.
- Anonymity: permuting the individuals in $U$ leaves $R_U$ unchanged.
- Binary independence: if $U(x)=U'(x)$ and $U(y)=U'(y)$, then $R_U$ and $R_{U'}$ agree on $\{x,y\}$.
- Ordinal level comparability: $R_U=R_{\varphi\circ U}$ for every strictly increasing $\varphi:\mathbb{R}\to\mathbb{R}$ applied to all individuals.
- Hammond equity: whenever, for some $j\neq k$, $u_i(x)=u_i(y)$ for all $i\notin\{j,k\}$ and the chain below holds, then $x\,R_U\,y$:

    $$
    u_j(y)<u_j(x)<u_k(x)<u_k(y).
    $$

**Theorem (Hammond 1976).** $F$ satisfies these axioms if and only if, for every profile,

$$
x\,R_U\,y\iff U(x)\succeq_L U(y),
$$

where $\succeq_L$ is the leximin ordering of $\mathbb{R}^n$.

## Depends on

- [Leximin social welfare ordering](leximin-social-ordering.md)

## Proof depends on

- [Leximin social welfare ordering](leximin-social-ordering.md)

## Expansion

- Use unrestricted domain, binary independence, Pareto indifference and $|X|\ge 3$ to reduce $F$ to a single ordering of $\mathbb{R}^n$ (welfarism).
- With anonymity and ordinal level comparability, show the ordering depends only on rank positions and is invariant under common monotone transforms.
- Use Hammond equity and strong Pareto to show that the worst-off differing rank decides, and conclude by induction on ranks that the ordering is leximin.

## Sources

- Hammond, P. J. (1976). [Equity, Arrow's Conditions, and Rawls' Difference Principle](https://doi.org/10.2307/1913445). Econometrica 44, 793.
