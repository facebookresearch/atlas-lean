# The distinguished polynomial of a product

Let $(A,\mathfrak m)$ be a commutative local ring with identity, complete and separated for the $\mathfrak m$-adic topology. For $s\in A[[X]]$ write $\bar s$ for coefficientwise reduction to $(A/\mathfrak m)[[X]]$. When $\bar s\ne0$, let $P_s$ be the distinguished polynomial in the Weierstrass preparation of $s$: it is monic and all its lower coefficients belong to $\mathfrak m$.

For $g,h\in A[[X]]$ with $\overline{gh}\ne0$, one has the polynomial identity

$$P_{gh}=P_gP_h.$$

The nonvanishing of the reduced product ensures both factors on the right are defined. It does not require the constant term of either series to be a unit.

## Related results

- [Formal Weierstrass preparation over a complete local ring](../preparation.md)
- [Multiplying Weierstrass factorizations at the same ideal](multiplying-given-factorizations.md)

## Sources

- Jesse Elliott, [*Factoring formal power series over principal ideal domains*](https://arxiv.org/pdf/1107.4860v4), arXiv:1107.4860v4, Lemma 7.3(1), pp. 19–20, for the product identity when $R$ is a domain embedded in its domain completion at a prime ideal and the product of the two series from $R[[X]]$ is distinguished in that completion. The complete local ring statement here is proved in Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.weierstrassDistinguished_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L856 "PowerSeries.weierstrassDistinguished_mul").
