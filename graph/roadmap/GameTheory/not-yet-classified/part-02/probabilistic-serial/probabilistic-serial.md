# Probabilistic serial mechanism with quotas

Let $N$ be a finite set of agents and $A$ a
finite set of object types, where each type $a$ has a supply $q_a \ge 1$ of identical copies, an
integer, with $\sum_a q_a \ge |N|$, and let each agent $i$ have a strict preference $\succ_i$ over
$A$, forming the profile $\succ$. Each type $a$ is treated as a divisible good, of which there are
$q_a$ units. The simultaneous eating algorithm starts at time $0$ with nothing eaten. At a time $t$,
with amounts $P_{i,a}$ of each type $a$ eaten by each agent $i$, let $R$ be the set of the types not
yet exhausted, those with $\sum_i P_{i,a} < q_a$; agent $i$ eats from his favorite type in $R$, the
type $a \in R$ with $a \succ_i b$ for every other $b \in R$, and $n_a$ is the number of agents who
eat from $a$. Every agent eats at unit speed for the time
$\Delta = \min(\{1 - t\} \cup \{(q_a - \sum_i P_{i,a}) / n_a : a \in R,\ n_a > 0\})$, which ends
the step. The probabilistic serial mechanism $\mathrm{PS}$ maps the profile $\succ$ to the matrix
$\mathrm{PS}(\succ)$ whose entry $\mathrm{PS}_{i,a}(\succ)$ is the amount of type $a$ that agent $i$
has eaten after $|N|$ steps.

## Sources

- introduced here, for the probabilistic serial mechanism of T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic serial mechanism", Theoretical Economics 9 (2014), 253–277 (the version read: the published open-access version), Section 4, p. 260, where it is the amount eaten when the algorithm stops, which they state happens within $|N|$ steps, for agents with strict preferences and quotas $q_a$ with $\sum_a q_a \ge |N|$; here every $q_a \ge 1$.
- A. Bogomolnaia and H. Moulin, "A new solution to the random assignment problem", Journal of Economic Theory 100 (2001), 295–328 (not read; unverified), as credited in T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches to the probabilistic serial mechanism*, Theoretical Economics 9 (2014), 253–277, Section 4, p. 260.
