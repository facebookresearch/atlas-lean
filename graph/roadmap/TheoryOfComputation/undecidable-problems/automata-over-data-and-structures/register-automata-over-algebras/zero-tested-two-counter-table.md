# Two-counter machines with a total zero-test table

A machine consists of a finite state set $Q$ and a total table

$$
\delta:Q\times\{0,1\}^2\longrightarrow Q\times\{-1,0,1\}^2.
$$

A configuration $(q,c_1,c_2)$ has state $q\in Q$ and counters $c_1,c_2\in\mathbb N$. In a step, use the entry $\delta(q,b_1,b_2)=(q',d_1,d_2)$ for which $b_k=0$ exactly when $c_k=0$, for $k=1,2$. The new configuration is $(q',c_1+d_1,c_2+d_2)$. The table may prescribe $d_k=-1$ only when $b_k=1$, so a decrement never makes a counter negative.

For designated states $q_0,q_f\in Q$, the target is reachable if a finite sequence of these steps takes $(q_0,0,0)$ to $(q_f,c_1,c_2)$ for some counter values. The sequence may be empty; the final counter values are not prescribed.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, p. 48:12, Definition 18 and the following reachability question.
