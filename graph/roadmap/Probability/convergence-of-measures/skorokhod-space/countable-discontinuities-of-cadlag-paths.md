# A càdlàg path has at most countably many discontinuities

Let $(E,r)$ be a metric space and $T > 0$. Suppose $x:[0,T]\to E$ is right-continuous
on $[0,T)$ and has a left limit in $E$ at every $t\in(0,T]$. Then the set

$$
\{t\in[0,T] : x\text{ is discontinuous at }t\}
$$

is at most countable. Continuity is relative to $[0,T]$, so the set can include $T$.

## Depends on

- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)

## Proof depends on

- [Càdlàg functions tend to their strict left limits](cadlag-strict-left-limit.md)
- [Every infinite subset of a compact space has a limit point](../../../Topology/compactness/compact-implies-limit-point-compact.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Expansion

It remains to check that for each $a > 0$ only finitely many jumps have size at least
$a$, allowing accumulation from either side and treating both endpoints. Check that
these sets for $a=1/n$ with $n\ge 1$ cover all discontinuities.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
