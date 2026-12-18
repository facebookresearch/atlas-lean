# Evaluation of an elementary symmetric polynomial

Let $R$ and $B$ be commutative semirings with identity, with $B$ an $R$-algebra. Let $I$ be a finite set and $b:I\to B$. For each integer $j\ge0$, evaluating the $j$th elementary symmetric polynomial in $R[X_i\mid i\in I]$ at $b$ gives the $j$th elementary symmetric sum of the multiset of the $b(i)$:

$$
\operatorname{ev}_b(e_j)=\sum_{\substack{J\subseteq I\\ |J|=j}}\prod_{i\in J} b(i).
$$

Equal values at different indices retain their multiplicities. The empty product is one and an empty sum is zero.

## Sources

- Mathlib, [`MvPolynomial.aeval_esymm_eq_multiset_esymm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean#L215-L217).
