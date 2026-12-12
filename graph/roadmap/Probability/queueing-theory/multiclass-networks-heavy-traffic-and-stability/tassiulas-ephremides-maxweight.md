# Tassiulas-Ephremides throughput optimality of MaxWeight scheduling

Scheduling by maximum queue-weighted service keeps a constrained queueing system stable for every arrival rate strictly inside the capacity region, which no policy can exceed.

**Theorem (Tassiulas–Ephremides).** Consider a discrete-time system of $d$ queues and a finite set $\mathcal S\subset\{0,1\}^d$ of feasible service vectors. In each slot, $A_i(t)\in\{0,1,\dots\}$ packets arrive to queue $i$, with $(A(t))_{t\ge0}$ i.i.d. over time, mean vector $\lambda$ and finite second moments; a service vector $s(t)\in\mathcal S$ is chosen, and $Q_i(t+1)=\max(Q_i(t)-s_i(t),0)+A_i(t)$. Let $\Lambda=\{x\in[0,\infty)^d:\ x\le v\text{ coordinatewise for some }v\in\operatorname{conv}\mathcal S\}$ be the capacity region. Under the MaxWeight policy $s(t)\in\arg\max_{s\in\mathcal S}\sum_iQ_i(t)s_i$ (ties broken by a fixed rule):

1. if there is $v\in\operatorname{conv}\mathcal S$ with $\lambda_i<v_i$ for every $i$, then for every finite initial state $\limsup_{T\to\infty}\frac1T\sum_{t<T}\mathbb E\sum_iQ_i(t)<\infty$; the hitting time of the finite set $\{q:\sum_iq_i\le B\}$ has finite expectation from every state for a suitable $B$; and consequently every closed communicating class of the queue-length chain is positive recurrent (in particular the chain is positive recurrent whenever it is irreducible on the set of states reachable from its initial state);
2. if $\lambda\notin\Lambda$, then under every scheduling policy $\liminf_{t\to\infty}\frac1t\sum_iQ_i(t)>0$ almost surely.

## Expansion

Use the quadratic Lyapunov function sum of Q_i^2 and compute its one-step conditional drift. Show that MaxWeight minimizes the linear term of the drift among all feasible schedules, so with the coordinatewise slack the drift is at most minus a positive multiple of the total queue length plus a constant. Foster's criterion then gives finite expected hitting times of a finite set and the time-average bound, hence positive recurrence of every closed communicating class, each of which must meet the finite set. For the converse, separate lambda from the capacity region by a hyperplane and apply the strong law of large numbers to the corresponding linear combination of queue lengths.

## Depends on

- [Foster's criterion for positive recurrence](../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)

## Proof depends on

- [Foster's criterion for positive recurrence](../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)

## Sources

- L. Tassiulas and A. Ephremides, Stability properties of constrained queueing systems and scheduling policies for maximum throughput in multihop radio networks, IEEE Transactions on Automatic Control 37 (1992), 1936-1948, <https://doi.org/10.1109/9.182479>.
