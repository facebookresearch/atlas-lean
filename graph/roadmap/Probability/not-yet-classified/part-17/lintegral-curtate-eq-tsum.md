# Curtate lifetime as a tail sum, for any measure

Let $T$ be a random variable with
values in $[0, \infty]$ and let $\lfloor T \rfloor$ be its integer part, with
$\lfloor \infty \rfloor = \infty$. Then $\lfloor T \rfloor = \sum_{k \ge 1} \mathbf 1\{T \ge k\}$
pointwise, and

$$\mathbb E\,\lfloor T \rfloor = \sum_{k=1}^\infty \mathbb P(T \ge k) \qquad
\text{in } [0, \infty].$$

If $T$ has no atoms at the integers, then
$\mathbb E\,\lfloor T \rfloor = \sum_{k \ge 1} \mathbb P(T > k)$. For the future lifetime $T_x$ of
a life aged $x$, $\mathbb E\,\lfloor T_x \rfloor$ is the curtate expectation of life $e_x$ and
$\mathbb P(T_x > k)$ is the survival probability ${}_k p_x$.

The probability and life-contingency formulas above use a probability measure. More generally,
for any measure $\mu$ on the sample space and measurable $T$, the same identities hold with
expectation replaced by the nonnegative integral against $\mu$ and each $\mathbb P(A)$ by the
mass $\mu(A)$.

## Sources

- derived here. The page cites D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life Contingent Risks*, Cambridge University Press (not read).
