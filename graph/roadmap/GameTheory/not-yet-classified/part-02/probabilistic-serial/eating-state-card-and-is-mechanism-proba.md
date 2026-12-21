# The eating algorithm with quotas ends by step $|N|$ and gives random assignments

Let $N$ be a finite set of agents and $A$ a finite set of object types, where each type $a$ has a
supply $q_a \ge 1$ of identical copies, an integer, with $\sum_a q_a \ge |N|$, and let each agent
$i$ have a strict preference $\succ_i$ over $A$, forming the profile $\succ$. The simultaneous
eating algorithm starts from the state $(0, 0)$, at time $0$ with nothing eaten. At a state $(t, P)$
of a time $t$ and the amounts $P_{i,a}$ of each type $a$ that each agent $i$ has eaten, let $R$ be
the set of the types not yet exhausted, those with $\sum_i P_{i,a} < q_a$; agent $i$ eats from his
favorite type in $R$, the type $a \in R$ with $a \succ_i b$ for every other $b \in R$, and $n_a$ is
the number of agents who eat from $a$. A step lets every agent eat at unit speed for the time
$\Delta = \min(\{1 - t\} \cup \{(q_a - \sum_i P_{i,a}) / n_a : a \in R,\ n_a > 0\})$ and leads to
the state $(t + \Delta, P')$, with $P'_{i,a} = P_{i,a} + \Delta$ if agent $i$ eats from $a$ and
$P'_{i,a} = P_{i,a}$ otherwise. Let $(\tau_k, P^{(k)})$ be the state after $k$ steps, and let
$\mathrm{PS}_{i,a}(\succ) = P^{(|N|)}_{i,a}$ be the amount of type $a$ that agent $i$ has eaten
after $|N|$ steps. Then:

1. if there is at least one agent, $\tau_{|N|} = 1$: the algorithm reaches time $1$ within $|N|$
   steps, and $(\tau_k, P^{(k)}) = (\tau_{|N|}, P^{(|N|)})$ for every $k \ge |N|$;
2. every agent has eaten exactly one unit, $\sum_a \mathrm{PS}_{i,a}(\succ) = 1$ for every agent
   $i$;
3. $\mathrm{PS}(\succ)$ is a random assignment: $0 \le \mathrm{PS}_{i,a}(\succ) \le 1$ for every
   agent $i$ and type $a$, $\sum_i \mathrm{PS}_{i,a}(\succ) \le q_a$ for every type $a$, and
   $\sum_a \mathrm{PS}_{i,a}(\succ) = 1$ for every agent $i$.

## Sources

- derived here, for the simultaneous eating algorithm of T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic serial mechanism", Theoretical Economics 9 (2014), 253–277 (the version read: the published open-access version), Section 4, p. 260, which states that the algorithm stops within $|N|$ steps, at time $1$, with every agent having eaten one unit in all, for agents with strict preferences and quotas $q_a$ with $\sum_a q_a \ge |N|$; here every $q_a \ge 1$.
