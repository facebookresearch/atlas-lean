# Evolving a one-loop coupling from a reference measurement

**Definition (partial evaluation rule).** Inputs are a fixed flavor count $n_f\in\{0,\ldots,16\}$, a reference momentum $Q_0>0$, a reference value $a_0>0$ at $Q_0^2$, and a target momentum $Q>0$. Put $b=b_0(n_f)$ and compute the dimensionless denominator

$$
d=1+b\,a_0\ln(Q^2/Q_0^2).
$$

Return $a_0/d$ if $d>0$; otherwise return **no value on the positive branch**, not zero or a negative coupling. This is an exact real-arithmetic rule for the truncated model, not a floating-point tolerance or a prescription for changing flavor number.

## Boundary check

At $Q=Q_0$, the logarithm is zero, so the step returns $a_0$. A target at which the denominator is zero must not be accepted.

## Depends on

- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)

## Proof depends on

None.

## Sources

- A. Deur, S. J. Brodsky and G. F. de Téramond, [*The QCD Running Coupling*](https://slac.stanford.edu/pubs/slacpubs/16250/slac-pub-16448.pdf), §3.2, Eqs. (3.15)–(3.17): the two-scale reciprocal relation, the integration scale and the one-loop solution. Their $\beta_0$ is $4\pi b$ here. The output rule restricts that relation to its positive branch.
