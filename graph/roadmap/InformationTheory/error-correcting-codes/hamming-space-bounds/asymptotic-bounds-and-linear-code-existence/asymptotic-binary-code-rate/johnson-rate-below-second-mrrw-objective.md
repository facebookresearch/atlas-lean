# The Johnson variational rate is strictly below the second MRRW objective at interior parameters

Let $h$ be the binary entropy in bits, $0 < \delta < 1/2$, $g(v) = h\bigl((1 - \sqrt{1 - v})/2\bigr)$ for $0 \le v \le 1$, and

$$F_\delta(r) = 1 + g(r^2) - g(r^2 + 2\delta r + 2\delta), \qquad 0 \le r \le 1 - 2\delta,$$

the objective whose infimum is the [second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md). Let $V_J(\delta)$ be the
[Johnson variational rate](johnson-variational-rate.md). Then for every $r$ with $0 < r < 1 - 2\delta$,

$$V_J(\delta) < F_\delta(r).$$

## Depends on

- [Johnson variational rate](johnson-variational-rate.md)
- [Second McEliece–Rodemich–Rumsey–Welch rate](second-mrrw-rate.md), for $g$ and $F_\delta$

## Proof depends on

None.

## Expansion

A good expansion states separately:

- the Johnson condition at $\beta=\gamma=0$ and $u=(1-\sqrt{1-r^2})/2$, as an inequality on $\alpha$ alone;
- that the objective then tends to $F_\delta(r)$ as $\alpha$ tends to the bound;
- that a small $\beta>0$, of the order of the distance to the bound, keeps the condition and lowers the objective below $F_\delta(r)$.

## Sources

- The main result is derived here, from the definitions of the linked pages.
