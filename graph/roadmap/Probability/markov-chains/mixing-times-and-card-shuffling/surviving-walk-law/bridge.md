# Transition and initial weights tilted by future survival

For finite states, nonnegative starting weights $μ$, transition weights $K$, masks $A$ and
horizon $n$, return an initial weight and a time-indexed transition function. The initial
weight at $u$ is $μ(u)h_0(u)/Z$. At $i\lt n$, the bridge from $u$ to $v$ has weight
$1_{A_i}(u)K_i(u,v)h_{i+1}(v)/h_i(u)$. A zero denominator gives weight zero, not a
probability distribution chosen arbitrarily on an impossible event.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96, gives the unconditioned survival count. The initial reweighting and conditional transition kernel are defined here.
