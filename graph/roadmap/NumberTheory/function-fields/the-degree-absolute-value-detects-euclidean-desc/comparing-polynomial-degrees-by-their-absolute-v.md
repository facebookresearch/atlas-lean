# Comparing polynomial degrees by their absolute values

Let $k$ be a finite field of order $q$. On $k[X]$ put $A(0)=0$ and $A(f)=q^{\deg f}\in\mathbb Z$ for $f\ne0$. For all polynomials $f,g$, $A(f)<A(g)$ if and only if $\deg f<\deg g$, with the degree of zero below every natural degree. Thus $A$ gives exactly the strict comparison used by the Euclidean structure.

Source: Mathlib, [CardPowDegree, line 85](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/CardPowDegree.lean#L85 "Polynomial.cardPowDegree_isEuclidean").
