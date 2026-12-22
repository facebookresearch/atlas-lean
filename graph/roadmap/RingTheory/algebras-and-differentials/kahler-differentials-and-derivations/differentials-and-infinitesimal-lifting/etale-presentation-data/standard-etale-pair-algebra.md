# The algebra presented by a standard étale pair

Let $R$ be a commutative ring with identity and $(f,g)$ a standard étale pair over $R$. Its associated $R$-algebra is the quotient

$$
B_{f,g}=R[X][Y]\big/(f(X),\;Yg(X)-1).
$$

The polynomial $f(X)$ is a constant with respect to the outer variable $Y$. The second relation makes the class of $Y$ the inverse of $g(X)$ in the quotient.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.144.1, Tag 00UB](https://stacks.math.columbia.edu/tag/00UB), for the presentation as a quotient with one polynomial inverted.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (11.13), pp. 67–68, for the extra-variable relation presenting a principal localization. The pinned construction uses this two-relation quotient as its definition.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePair.Ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L63 "StandardEtalePair.Ring").
