# Increment gadget with split lower and upper bounds

Figure 5(b) of André, Lime and Roux gives the following fragment for an instruction that increments the first counter and goes from machine state $q_i$ to $q_j$. It uses clocks $x,y,z$, a rational lower-bound parameter $a^-$ and a rational upper-bound parameter $a^+$, both in $[0,1]$. In place of the one-parameter test $y=1+a$, the edge tests $y\ge 1+a^-$ and the source location enforces $y\le 1+a^+$.

From $q_i$ an edge guarded by $x=0$ enters $l_{i1}$ without a reset. The invariant at $l_{i1}$ is $z\le 1$ and $y\le 1+a^+$. Two paths lead from there to $l_{i3}$:

- Via $l_{i2}$, first test $z=1$ and reset $z$, then test $y\ge 1+a^-$ and reset $y$. The invariant at $l_{i2}$ is $y\le 1+a^+$.
- Via $l'_{i2}$, first test $y\ge 1+a^-$ and reset $y$, then test $z=1$ and reset $z$. The invariant at $l'_{i2}$ is $z\le 1$.

At $l_{i3}$ the invariant is $x\le 1$. The edge from $l_{i3}$ to $q_j$ tests $x=1$ and resets $x$. Each reset changes only the clock named.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime and O. H. Roux, [“Reachability and liveness in parametric timed automata”](https://arxiv.org/pdf/2004.09171v4), *Logical Methods in Computer Science* 18(1):31 (2022), §2.5, Figure 2(b), and the proof of Theorem 5.1, especially Figure 5(b), p. 31:24.
