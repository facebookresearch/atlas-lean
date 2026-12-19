# Reusing a dense choice with two counters

Two purely dense-choice counters $z_1,z_2$, initially zero, can reproduce a fraction $\delta_0\in(0,1)$ chosen on the first move. That move adds $\delta_0$ to $z_1$ and leaves $z_2$ at zero. The machine then alternates the following two transfers:

- Starting from $(\delta_0,0)$, it subtracts the same fresh choice $\delta_1$ from $z_1$ that it adds to $z_2$. It can pass the following test $z_1=0$ only when $\delta_1=\delta_0$, leaving $(0,\delta_0)$.
- Starting from $(0,\delta_0)$, it adds a fresh choice $\delta_2$ to $z_1$ and subtracts it from $z_2$. It can pass the following test $z_2=0$ only when $\delta_2=\delta_0$, returning to $(\delta_0,0)$.

Thus each transfer that passes its zero test uses the original fraction. The choice is still made anew on each move; it is the test that enforces equality.

## Depends on

- [Dense-choice counter machines](dense-choice-counter-machines.md)

## Proof depends on

None.

## Sources

- F. Bouchy, A. Finkel and P. San Pietro, [“Dense-choice counter machines revisited”](https://doi.org/10.1016/j.tcs.2014.04.029), *Theoretical Computer Science* 542 (2014), 17–31, §3.1, proof of Proposition 3.1, p. 25: the transitions through $q_0,q_1,q_2,q_3,q_4$ and back to $q_1$.
