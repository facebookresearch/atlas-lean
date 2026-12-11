# Reachability from zero with four lossy counters

Let $M=(C,Q,q_0,\Delta)$ have counters $C=\{c_1,c_2,c_3,c_4\}$, a finite set $Q$ of control locations, an initial location $q_0\in Q$, and a finite set $\Delta$ of instructions. A configuration is a pair $(p,u)\in Q\times\mathbb N^C$. Write $v\le u$ for componentwise comparison and $u[c\mapsto t]$ for the valuation obtained by replacing the value of $c$ by $t$.

An instruction $(p,\mathrm{op},q)\in\Delta$ takes $(p,u)$ to $(q,v)$ under the following conditions:

- For an increment of $c$, $v\le u[c\mapsto u(c)+1]$.
- For a decrement of $c$, $v(c)+1\le u(c)$ and $v(d)\le u(d)$ for each $d\ne c$.
- For a zero test on $c$, $u(c)=0$ and $v\le u$.

The reachability set $\operatorname{Reach}(M)$ consists of the configurations reachable by a run from $(q_0,\mathbf 0)$, where $\mathbf 0$ assigns zero to every counter.

## Depends on

- [Counter instructions and configurations](../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=28), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.1, pp. 9:28–29; §8.2.1, condition (E3.2) for the decrement inequality.
