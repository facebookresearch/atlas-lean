# The Hamming variational rate is strictly below the first MRRW rate

Let $h$ be the binary entropy in bits and $0 < \delta < 1/2$. Let $V_H(\delta)$ be the [Hamming variational rate](hamming-variational-rate.md), the
infimum of $h(a) - h(b)$ over $0 \le b < a \le 1/2$ with

$$1 - 2\delta < \frac{2(a - b)(1 - a - b)}{\sqrt{a(1 - a)}},$$

and let $R_1(\delta) = h\bigl(1/2 - \sqrt{\delta(1 - \delta)}\bigr)$ be the first comparison rate of
[the classical first bound](asymptotic-binary-code-rate.md). Then

$$V_H(\delta) < R_1(\delta).$$

## Depends on

- [Hamming variational rate](hamming-variational-rate.md)
- [Asymptotic binary code rate and the classical first bound](asymptotic-binary-code-rate.md)

## Proof depends on

None.

## Expansion

A good expansion states separately:

- that the pairs with $b=0$ have the infimum $R_1(\delta)$;
- that pairs $(a_0+s,\kappa s)$, with $a_0=1/2-\sqrt{\delta(1-\delta)}$ and a small fixed $\kappa>0$, are feasible for all small $s>0$;
- that their values are below $R_1(\delta)$ for small $s$, as $h(\kappa s)$ is of larger order than $s$.

## Sources

- The main result is derived here, from the definitions of the linked pages.
