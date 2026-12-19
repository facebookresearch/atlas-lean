# Four-counter finiteness with losses after an instruction

Let $M=(C,Q,q_0,\Delta)$ have four counters $C=\{c_1,c_2,c_3,c_4\}$, a finite set of locations $Q$, an initial location $q_0$, and finitely many instructions $(p,\mathrm{op},q)$. A configuration is $(p,u)$ with $u:C\to\mathbb N$. Write $v\le u$ for coordinatewise comparison and $u[c\mapsto b]$ for replacement of just the $c$ coordinate.

An instruction from $p$ to $q$ permits the step from $(p,u)$ to $(q,v)$ under the following conditions:

- Increment $c$: $v\le u[c\mapsto u(c)+1]$.
- Decrement $c$: $v(c)+1\le u(c)$ and $v(d)\le u(d)$ for every $d\ne c$.
- Test $c$ for zero: $u(c)=0$ and $v\le u$.

Thus the zero test inspects the source valuation, before the losses of this step. The **finiteness problem** asks, given $M$, whether the set $\mathrm{Reach}(M)$ of configurations reachable by a finite run from $(q_0,\mathbf 0)$ is finite, where $\mathbf 0$ sets every counter to zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.1, pp. 9:28–9:29 (steps and reachability from zero); §8.2.1, condition (E3.2), p. 9:29 (decrement inequality).
