# Tetrahedral tilings of the lamplighter group

Use the lamplighter group $\mathcal L=(\bigoplus_{t\in E}\mathbb Z/2)\rtimes\mathbb Z$, with lamps indexed by $E=\mathbb Z+\tfrac12$. Write an element as $(f,n)$, where $f:E\to\mathbb Z/2$ has finite support and $n\in\mathbb Z$. Multiplication is $(f,n)(h,m)=(f+\sigma^n h,n+m)$, where $(\sigma^n h)(t)=h(t-n)$ for $t\in E$ and lamp values are added modulo $2$. Set $a=(0,1)$ and $b=(\delta_{1/2},1)$, where $0$ is the zero lamp function and $\delta_{1/2}$ is $1$ at $1/2$ and $0$ elsewhere. Thus right multiplication by either generator advances the head from $n$ to $n+1$, and only right multiplication by $b$ toggles the lamp at $n+\tfrac12$.

For a finite nonempty color set $C$, a tetrahedral tileset is a subset $\Delta\subseteq C^4$. Its valid tilings are the vertex colorings $x:\mathcal L\to C$ satisfying

$$
(x(g),x(ga),x(gab^{-1}),x(gb))\in\Delta\qquad\text{for every }g\in\mathcal L.
$$

The order of the four positions is part of the convention.

## Depends on

- [Lamplighter group](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/lamplighter.md)

## Proof depends on

None.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", Transactions of the American Mathematical Society (2026), doi:10.1090/tran/9765; arXiv:2402.14508v1, Sections 2.1 and 4.3, pp. 4–5 and 14.
