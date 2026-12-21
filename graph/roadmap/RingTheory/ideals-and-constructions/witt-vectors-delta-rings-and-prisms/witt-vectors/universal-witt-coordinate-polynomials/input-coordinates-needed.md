# The first input coordinates suffice to compute a given output coordinate

Let $p$ be prime, $I$ a finite set, and $\Phi\in\mathbb Z[T_i:i\in I]$. Write $P_n(\Phi)$ for its $n$th polynomial in the [universal integral family](universal-integral-family.md) in variables $X_{i,j}$, where $i$ labels an input and $j$ numbers one of its coordinates. For every $n\in\mathbb N$,

$$\operatorname{vars}(P_n(\Phi))\subseteq I\times\{0,\ldots,n\}.$$

Here a variable belongs to $\operatorname{vars}$ if it occurs with positive exponent in a monomial with nonzero coefficient. The bound is inclusive and is only an upper bound: not every allowed variable must occur.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [wittStructureInt_vars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/StructurePolynomial.lean#L386 "wittStructureInt_vars").
