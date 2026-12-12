# Untimed projection of a reversed four-counter run

Let $M=(C,Q,q_0,\Delta)$ be a four-counter lossy machine, with $C=\{c_1,c_2,c_3,c_4\}$. The letters of the encoding are the locations, instructions and counter names of $M$. Represent a valuation $u:C\to\mathbb N$ by the finite word

$$
E(u)=c_1^{u(c_1)}c_2^{u(c_2)}c_3^{u(c_3)}c_4^{u(c_4)}.
$$

Consider a run $(p_0,u_0),\ldots,(p_n,u_n)$ from $(p_0,u_0)=(q_0,\mathbf 0)$, where $\delta_i$ is the instruction from configuration $i-1$ to configuration $i$ for $1\le i\le n$. The **untimed projection** of its reversal encoding is

$$
p_n\,\delta_n\,E(u_n)\;\cdots\;p_1\,\delta_1\,E(u_1)\;p_0\,E(u_0).
$$

The initial valuation contributes no counter letters. A run of length zero contributes just $q_0$. This projection specifies the sequence of letters, not which timestamp assignments encode the run.

## Depends on

- [Four-counter machines, instructions and runs](four-counter-finiteness-problem.md)
- [Timed words over a finite alphabet](reset-point-timed-automata.md)

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.2.1, pp. 9:29–9:30, (8.1), (8.2) and (F1) (finite projection); §8.3.1, p. 9:32 (timed reversal encoding).
- The same authors, [“Determinisability of One-Clock Timed Automata”](https://doi.org/10.4230/LIPIcs.CONCUR.2020.42), *CONCUR 2020*, §5.1, p. 42:13 (the displayed timed-run encoding in this order).
