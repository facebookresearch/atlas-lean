# Prior-averaged cost from error-dependent sample size bounds

Let $\Theta$ be finite, $\pi$ a probability vector on $\Theta$ with every $\pi_i>0$, $I_i>0$ for each $i$, and $m>0$. Let $C\subseteq(0,1)$ have $0$ as an accumulation point, and for $c\in C$ let $n_i(c)\in[0,\infty]$, $a_i(c)\in[0,1]$ and $B_c\in[0,\infty]$ satisfy:

1. for every $\delta\in(0,1/2)$ with $\max_ia_i(c)\le\delta$, $I_in_i(c)\ge(1-2\delta)\log\frac{1-\delta}{\delta}$ for each $i$;
2. $B_c\ge\sum_i\pi_i\bigl(c\,n_i(c)+m\,a_i(c)\bigr)$.

Write $b_c=\log(1/c)$ and take limits as $c\to0$ within $C$. If $B_c=O(cb_c)$, then $\max_ia_i(c)=O(cb_c)$. If $\max_ia_i(c)=O(cb_c)$, then $\liminf n_i(c)/b_c\ge1/I_i$ for each $i$. In all cases,

$$
\liminf_{c\to0}\frac{B_c}{cb_c}\ge\sum_i\frac{\pi_i}{I_i}.
$$

## Depends on

None.

## Proof depends on

- [The logarithm is sublinear at infinity](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/the-logarithm-is-sublinear-at-infinity.md): $\log b/b\to0$ as $b\to\infty$.
- $\log(1/c)\to\infty$ as $c\downarrow0$ (Mathlib, `Real.tendsto_log_atTop`), and $c\log(1/c)\to0$ as $c\downarrow0$ (Mathlib, `Real.tendsto_log_mul_rpow_nhdsGT_zero` with exponent $1$).
- A finite liminf along a countably generated filter is the limit along some sequence (Mathlib, `Filter.exists_seq_tendsto_liminf`).
- For extended reals, the liminf of a sum is at least the sum of the liminfs (Mathlib, `EReal.le_liminf_add`); nonnegative extended values embed in the extended reals.
- The logarithm is continuous at $1$ (Mathlib, `Real.continuousAt_log`), so $\log(1-\delta_c)\to0$.

## Expansion

- Formalize the passage from error-dependent sample size bounds to prior-averaged cost.

## Sources

- The result is derived here.
