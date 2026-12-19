# Two-counter machines with a zero-test table

A machine has a finite nonempty set $S$ of control states and two counters with values $z_1,z_2\in\mathbb N$ (including zero). Its entire instruction table is a function

$$
\Gamma:S\times\{0,1\}^2\longrightarrow S\times\{(0,0),(1,0),(-1,0),(0,1),(0,-1)\}.
$$

In configuration $(s,z_1,z_2)$, set $b_k=1$ if $z_k>0$ and $b_k=0$ otherwise. If $\Gamma(s,b_1,b_2)=(s',\delta)$, the next control state is $s'$ and the new counter pair is $(z_1,z_2)+\delta$. The table must never decrement a counter whose bit is zero. Thus the bits of **both** counters are available at a step, but at most one counter changes, and then by one unit.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Gamarnik and D. Katz, “On deciding stability of multiclass queueing networks under buffer priority scheduling policies,” *Annals of Applied Probability* 19 (2009), 2008–2037, [doi:10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597). [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §3.1, the configuration update function and its consistency condition.
