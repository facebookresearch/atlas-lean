# Minimizers of the second MRRW objective

Let $h$ be the binary entropy in bits, $0 < \delta < 1/2$, and let $g$ and $F_\delta(r) = 1 + g(r^2) - g(r^2 + 2\delta r + 2\delta)$, for
$0 \le r \le 1 - 2\delta$, be as on the page of the [second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md) $R_2(\delta)$, the infimum of
$F_\delta$. Let $R_1(\delta) = h\bigl(1/2 - \sqrt{\delta(1 - \delta)}\bigr)$ be the first comparison rate of
[the classical first bound](asymptotic-binary-code-rate.md).

1. $F_\delta(1 - 2\delta) = R_1(\delta)$.
2. There is $r_1 > 0$ such that $F_\delta(r) < F_\delta(0)$ for $0 < r < r_1$.
3. Consequently $R_2(\delta) = F_\delta(r_*)$ for some $r_*$ with $0 < r_* \le 1 - 2\delta$: the infimum is a minimum, and it is attained at the
   right end point or at an interior point, never at $0$.

## Depends on

- [Second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md)
- [Asymptotic binary code rate and the classical first bound](asymptotic-binary-code-rate.md)

## Proof depends on

None.

## Expansion

A good expansion states the three items on separate pages: the value at the right end point, the decrease of $F_\delta$ just to the right of $0$, and the existence of a minimizer, from the continuity of $F_\delta$.

## Sources

- The main result is derived here, from the definitions of the linked pages.
