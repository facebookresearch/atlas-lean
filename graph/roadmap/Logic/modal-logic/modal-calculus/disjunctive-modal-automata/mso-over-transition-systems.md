# Monadic second-order logic over transition systems

Fix a set $A$ of action labels and a set $P$ of proposition symbols. A transition model has a nonempty state set $S$, a binary relation $R_a\subseteq S\times S$ for each $a\in A$, and a unary predicate $V_p\subseteq S$ for each $p\in P$.

The monadic second-order language of these models has individual variables $x,y,\ldots$ and set variables $X,Y,\ldots$. Its atomic formulas are $x=y$, $R_a(x,y)$, $p(x)$, and $X(x)$. Formulas are finite and are built using Boolean connectives and quantifiers over either sort of variable. Individual variables range over $S$, and set variables range over all subsets of $S$. Equality compares states, $R_a(x,y)$ tests the $a$-transition relation, and $p(x)$ and $X(x)$ test membership in $V_p$ and in the subset assigned to $X$, respectively.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi”, Handbook of Modal Logic, Elsevier (2007), pp. 721–756, doi:10.1016/S1570-2464(07)80015-2; Section 8.1, authors’ preprint, pp. 23–24.
