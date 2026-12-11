# Hahn evaluation fixes constant series

Let $R$ be a commutative ring with identity and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. Let $x\in R[[t^\Gamma]]$ be any Hahn series, and let $C(r)\in R[[X]]$ be the constant power series associated to $r\in R$. Under Hahn evaluation,

$$E_x(C(r))=r\mathbin{\cdot}1.$$

This identifies a constant input with the corresponding constant series in the target, without an order condition on the argument.

## Related results

- [Evaluation from ordinary power series to Hahn series](evaluation-homomorphism.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.heval_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L191 "PowerSeries.heval_C").
