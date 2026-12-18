# Explicit shape of Fieller's set

Let $a$ and $b$ be real, let $v_{aa} \ge 0$,
$v_{bb} \ge 0$ and $v_{ab}^2 \le v_{aa} v_{bb}$ (a positive semidefinite covariance), let $z > 0$,
and let $A = b^2 - z^2 v_{bb}$, $B = ab - z^2 v_{ab}$ and $D = a^2 - z^2 v_{aa}$. Then:

1. Fieller's set $\{\theta : (a - \theta b)^2 \le z^2 (v_{aa} - 2\theta v_{ab} + \theta^2 v_{bb})\}$
   is $\{\theta : A\theta^2 - 2B\theta + D \le 0\}$;
2. $A > 0$ if and only if $|b| > z\sqrt{v_{bb}}$;
3. if $A > 0$, then $B^2 - AD \ge 0$, the set contains $a / b$, and it is the closed interval
   $[(B - \sqrt{B^2 - AD})/A,\ (B + \sqrt{B^2 - AD})/A]$;
4. if $A < 0$ and $B^2 - AD > 0$, then $(B + \sqrt{B^2 - AD})/A < (B - \sqrt{B^2 - AD})/A$ and the
   set is the complement of the open interval between them; if $A < 0$ and $B^2 - AD \le 0$, the
   set is the whole real line;
5. if $A = 0$, the set is $[D/(2B), \infty)$ if $B > 0$ and $(-\infty, D/(2B)]$ if $B < 0$; if
   $A = 0$ and $B = 0$, it is the whole real line when $D \le 0$, and when $D > 0$ it is empty,
   $b = 0$ and $v_{bb} = 0$.

## Sources

- S. Burgess, D. S. Small and S. G. Thompson, *Statistical Methods in Medical Research* 26 (2017), 2333–2355, §3.4.2, which lists, for normally distributed estimates, the three forms of Fieller's interval (a closed interval, the union of two closed half-lines, an unbounded interval). The quadratic, the endpoints, the criteria and the case $A = 0$ are derived here.
