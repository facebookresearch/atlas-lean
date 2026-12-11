# Linear entropy cost at the critical Gaussian row width

Let $d\ge100$ be an integer, $q=m=\lfloor d/10\rfloor$, $r=\lfloor d/2\rfloor-\lfloor d/10\rfloor$, and $\ell=m+r$. Then $m,r,q\ge1$, $q\le r$, and $\ell<d-1$. For real numbers $I,H,E,L$ with $0\le I\le H\le d^2$, $E\le1+2\log(20(d+1+H)+1)$, and $0\le L\le H+E$, the sum of costs satisfies

$$
\frac{I}{q}+2E+1+18d+5\ell+\log(1+L)\le1000d.
$$

## Proof

The integer widths satisfy $\ell=\lfloor d/2\rfloor$, $r\ge q$, and $d\le20q$: for the middle inequality use $2\lfloor d/10\rfloor\le\lfloor d/5\rfloor\le\lfloor d/2\rfloor$, and for the last use $q\ge d/10-1\ge d/20$. In particular $\ell<d-1$ and $I/q\le20d$, while $1+18d+5\ell\le24d$. The entropy estimate uses $20(d+1+H)+1\le61d^2$. Expanding its logarithm and using $\log x\le x$ for $x>0$ gives $E\le127d$. Since $1+L\le1+d^2+127d\le129d^2$, the same argument gives $\log(1+L)\le131d$. Summing these four bounds gives at most $429d\le1000d$. The integer hypotheses come from the prescribed truncated widths; no replacement by real-valued widths is needed.

## Sources

- OpenAI, [`critical_entropy_scalars` and `critical_dimensions`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L156-L183) and the final arithmetic in [`criticalComparisonMain`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/Comparison.lean#L197-L226).
