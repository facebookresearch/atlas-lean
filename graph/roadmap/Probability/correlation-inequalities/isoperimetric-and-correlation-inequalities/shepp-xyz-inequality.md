# Shepp's XYZ inequality

For a uniformly random linear extension of a finite poset, the events that x precedes y and that x precedes z are positively correlated: Shepp's XYZ inequality.

**Theorem (Shepp).** Let $(P,\preceq)$ be a finite partially ordered set and let $\sigma$ be a linear extension of $P$ chosen uniformly at random among all linear orders on $P$ extending $\preceq$. For all $x,y,z\in P$, writing $x<_\sigma y$ for the event that $x$ precedes $y$ in $\sigma$,

$$
P\big(x<_\sigma y\ \text{and}\ x<_\sigma z\big)\ge P\big(x<_\sigma y\big)\,P\big(x<_\sigma z\big).
$$

## Expansion

Shepp encodes linear extensions as integer labellings and considers the distributive lattice of labellings $\lambda:P\to\{1,\dots,N\}$ respecting the order, ordered so that the events $\{\lambda(x)<\lambda(y)\}$ and $\{\lambda(x)<\lambda(z)\}$ are increasing; the uniform measure on such labellings satisfies the FKG lattice condition, and letting $N\to\infty$ recovers the uniform linear extension, so the FKG inequality gives positive correlation. Pages needed: linear extensions of posets as a definition, the labelling lattice, and the FKG inequality on distributive lattices.

## Depends on

- [FKG inequality](../harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)

## Proof depends on

- [FKG inequality](../harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)
- [FKG lattice condition](../harris-fkg-bk/increasing-events-and-the-fkg-lattice-condition/fkglattice-condition.md)

## Sources

- L. A. Shepp, The XYZ conjecture and the FKG inequality, Annals of Probability 10(3) (1982), 824-827, main theorem, <https://doi.org/10.1214/aop/1176993791>
