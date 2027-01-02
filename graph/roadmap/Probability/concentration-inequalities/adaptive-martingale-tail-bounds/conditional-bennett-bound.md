# Bennett's conditional exponential moment bound

Let $\mathcal G$ be a sub-$\sigma$-field of a probability space
$(\Omega,\mathcal F,\Pr)$. Let $D$ be a square-integrable real random
variable and $b>0$ a constant. Suppose that $D\le b$ and
$\mathbb E[D\mid\mathcal G]\le 0$ almost surely. Write
$V=\mathbb E[D^2\mid\mathcal G]$ for the conditional second moment.

For each real $s\ge 0$, put $c_b(s)=(e^{sb}-1-sb)/b^2$.
Then $e^{sD}$ is integrable and almost surely

$$
\mathbb E[e^{sD}\mid\mathcal G]\le 1+c_b(s)V\le \exp(c_b(s)V).
$$

Both inequalities are equalities at $s=0$. No lower bound on $D$ is
assumed.

## Depends on

- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Bennett's scalar exponential bound](bennett-one-step-mgf-bound.md)
- [Integrals over sets in the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Expansion

The conditional estimate needs the scalar bound for all negative
arguments as well as positive ones. The integrability checks concern
the exponential and its quadratic upper bound separately.

## Sources

The conditional bound is derived here.
