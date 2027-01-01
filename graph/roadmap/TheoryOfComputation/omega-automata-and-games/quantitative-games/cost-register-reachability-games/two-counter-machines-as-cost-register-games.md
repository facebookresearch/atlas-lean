# A cost register game that follows a two-counter machine

Let $P$ be a deterministic [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with a start label $s_0$. Its *halting* labels are those that occur in $P$ but have no instruction, together with $s_0$ if $s_0$ has none.

Let $\mathcal G_P$ be the [reachability game](reachability-games-on-additive-cost-register-aut.md) over $\mathbb Z$ with the registers $v_1,m_1,v_2,m_2,z$, the input symbols $\mathsf{pos}$ and $\mathsf{zero}$, the labels of $P$ and four further states $C_i^{+}$, $C_i^{0}$ ($i=1,2$) as states, the start state $s_0$, and the following transitions. Registers that are not mentioned keep their values.

- If the instruction of $s$ increments register $i$ and goes to $t$, then both symbols lead from $s$ to $t$, adding $1$ to $v_i$ and $-1$ to $m_i$.
- If the instruction of $s$ tests register $i$, goes to $t$ after a decrement and to $t'$ if the register is zero, then $\mathsf{pos}$ leads from $s$ to $t$, adding $-1$ to $v_i$ and $1$ to $m_i$, and also to $C_i^{+}$; and $\mathsf{zero}$ leads from $s$ to $t'$ and also to $C_i^{0}$.

There are no other transitions. The accepting states are the halting labels with output $z$, the states $C_i^{+}$ with output $m_i+1$ and the states $C_i^{0}$ with output $v_i$.

Then the system has a winning strategy with budget $0$ in $\mathcal G_P$ if and only if the run of $P$ from $\langle s_0,0,0\rangle$ reaches a halting label.

## Depends on

- [Reachability games on additive cost register automata](reachability-games-on-additive-cost-register-aut.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Expansion

Compare the game with the cited halting gadget, which starts from machines with integer-valued counters and sign tests. The proof uses only the definitions.

## Sources

- R. Alur and M. Raghothaman, "Decision problems for additive regular functions", in *Automata, Languages, and Programming (ICALP 2013), Part II*, Lecture Notes in Computer Science 7966, pp. 37–48, Springer, 2013, doi:10.1007/978-3-642-39212-2_7; in the numbering of arXiv:1304.7029v1, Definition 14 and Theorem 7, Section 5 (not read; unverified), for the idea of the challenge states.
- The game in this form and the equivalence are derived here.
