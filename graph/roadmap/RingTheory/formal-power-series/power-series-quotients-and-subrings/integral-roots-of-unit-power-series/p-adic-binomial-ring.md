# The binomial ring of $p$-adic integers

For every prime $p$, the ring $\mathbb Z_p$ of $p$-adic integers is a binomial ring. In terms of rising factorials, for every $z\in\mathbb Z_p$ and integer $r\ge 0$ there is a unique $b\in\mathbb Z_p$ such that

$$
r!\,b=\prod_{j=0}^{r-1}(z+j).
$$

The product is $1$ when $r=0$.

## Sources

- Mathlib, [the binomial ring structure on the $p$-adic integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/MahlerBasis.lean#L50-L82) and [the binomial ring axioms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L71-L83).
