# The ultrafilter lift preserves next-time term membership

Let $M$ be a topological temporal model on a nonempty strict linear order $F=(W,<)$, with nonempty spatial universe $X$ and interior operator $I$. Write $U_M(\tau,w)$ for the extension of a term in $M$ at time $w$. Use terms generated from spatial variables by complement, intersection, interior and next. A next term has the extension of its operand at the immediate successor, or the empty extension if there is no immediate successor. Let $V$ be the set of ultrafilters on $\mathcal P(X)$, that is, maximal upward-closed families containing $X$ but not the empty set and closed under finite intersections. For $x,y\in V$, set $xRy$ when $I(A)\in x$ implies $A\in y$ for every $A\subseteq X$. Let $K$ have the same time flow and the topology of $R$-upward-closed subsets of $V$. Write $V_K(\tau,w)$ for the extension of a term in $K$ at time $w$, with variable extensions given by $V_K(p,w)=\{x\in V:U_M(p,w)\in x\}$. Then for every term $\tau$ of the specified syntax, $w\in W$ and $x\in V$, one has $x\in V_K(\tau,w)$ if and only if $U_M(\tau,w)\in x$.

## Depends on

- [Model](../model.md)
- [Term](../term.md)

## Proof depends on

None.

## Sources

- D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining Spatial and Temporal Logics: Expressiveness vs. Complexity", Journal of Artificial Intelligence Research 23 (2005), doi:10.1613/jair.1537, Appendix B, equation (12) and its next-time case in the proof of Lemma B.1(ii), pp. 200–201.
