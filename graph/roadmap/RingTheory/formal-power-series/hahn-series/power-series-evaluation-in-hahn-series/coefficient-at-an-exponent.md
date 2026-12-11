# A coefficient of Hahn evaluation is a finite sum

Let $R$ be a commutative ring with identity and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. Let $x\in R[[t^\Gamma]]$, $f=\sum_{n\geq0}a_nX^n\in R[[X]]$, and $\gamma\in\Gamma$. Write $[t^\gamma]y$ for the coefficient of the Hahn series $y$ at exponent $\gamma$. Then

$$[t^\gamma]E_x(f)=\sum_{n\geq0}[t^\gamma]F_x(f)_n.$$

Only finitely many summands on the right are nonzero at this particular exponent. The family $F_x(f)$ uses $a_n x^n$ at positive order and the terms for the zero argument otherwise. The finite sum is over the actual contributions at $\gamma$; no uniform cutoff in $n$ is assumed.

## Related results

- [The terms of a power series at a positive-order Hahn series](terms-at-positive-order.md)
- [The evaluation family outside positive order](family-at-nonpositive-order.md)
- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), 9 December 2008, §3.1, p. 4, equation (2), for coefficientwise summation of a Noetherian family. The specialization to this evaluation family for every argument is the pinned identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.coeff_heval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L210 "PowerSeries.coeff_heval").
