# Evaluating polynomial classes at a prescribed root

Let $R$ and $S$ be commutative rings with identity and $i:R\to S$ a unital ring homomorphism. For $g\in R[X]$, write $i_*(g)\in S[X]$ for the polynomial obtained by applying $i$ to its coefficients.

Let $f\in R[X]$ and $a\in S$ satisfy $i_*(f)(a)=0$. The ring homomorphism $\widetilde i_a:R[X]/(f)\to S$ induced by evaluation at $a$ satisfies

$$
\widetilde i_a([g])=i_*(g)(a)
$$

for every $g\in R[X]$, where $[g]$ denotes its class modulo $(f)$.

## Sources

- Mathlib, [evaluation on a polynomial class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L298 "AdjoinRoot.lift_mk").
