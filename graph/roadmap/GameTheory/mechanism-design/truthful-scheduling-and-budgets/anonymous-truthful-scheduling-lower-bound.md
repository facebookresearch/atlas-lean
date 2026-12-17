# Ashlagi–Dobzinski–Lavi: truthful anonymous scheduling mechanisms allocate ordered instances to the lowest machine

On m unrelated machines with positive private processing times, every truthful, anonymous and decisive allocation rule gives all jobs to machine 1 on every ordered instance; hence truthful anonymous mechanisms have approximation ratio at least m for the makespan and the sum of completion times and at least m^(1−1/p) for the ℓp norm, all attained by VCG.

**Theorem (Ashlagi, Dobzinski and Lavi, 2012).** There are $m$ machines and $n$ jobs; machine $i$ privately knows its processing times $t_i = (t_i^1, \dots, t_i^n)$, an instance is $t = (t_1, \dots, t_m) \in T = \mathbb R_{>0}^{m \times n}$, and a deterministic allocation rule $f : T \to A$ assigns every job to one machine. An instance has *no ties* if $t_i^j \ne t_{i'}^j$ for all machines $i \ne i'$ and every job $j$. The rule $f$ is *anonymous* if for every instance $t$ with no ties and every two machines $i, i'$: if machine $i$ receives $S_i$ in $f(t)$, then machine $i'$ receives $S_i$ in $f(\tilde t)$, where $\tilde t$ swaps the cost vectors of $i$ and $i'$; nothing is required on instances with ties. It is *decisive* if for some constant $c \ge 1$ (which may depend on $m, n$) any machine $i$ with $t_i^j < \min_{i' \ne i,\, j'} t_{i'}^{j'}/c$ for every job $j$ receives all jobs; every $\alpha$-approximation for the makespan, an $\ell_p$ norm or the sum of completion times is decisive. Call $t$ *ordered* if $t_m^j > \dots > t_2^j > t_1^j$ for every job $j$. Then:

1. every truthful (dominant-strategy) mechanism whose allocation rule is anonymous and decisive allocates all jobs to machine 1 on every ordered instance; the proof uses only weak monotonicity of the allocation rule;
2. consequently, every truthful anonymous mechanism has approximation ratio at least $m$ for the makespan, at least $m^{1 - 1/p}$ for the $\ell_p$ norm of the loads ($p \ge 1$), and at least $m$ for the sum of completion times, and the VCG mechanism, which gives each job to a machine of lowest reported time, attains exactly these ratios.

For the makespan, the witness is an ordered instance with $n = m$ jobs and $1 + \varepsilon > t_m^j > \dots > t_1^j = 1$: the mechanism's makespan is $m$ while the optimum is at most $1 + \varepsilon$. Here an $\alpha$-approximation must achieve value at most $\alpha$ times the optimum on every instance.

## Expansion

The proof of item 1 works with weak monotonicity rather than payments: if machine $i$ gets $S_i$ at $t$ and $S_i'$ at $(t_i', t_{-i})$, then $t_i(S_i) - t_i(S_i') \le t_i'(S_i) - t_i'(S_i')$. Two consequences (Claim 2.1) let one lower a machine's times on its jobs and raise them on others without changing its bundle, and exclude a set of jobs whose times rise by enough. The argument defines, for $J \subseteq N$ and $2 \le i \le m + 1$, the $(J, i)$-projections of an ordered instance $t$: machine $1$ keeps its times on $J$ and gets a tiny time $\delta$ on the other jobs, machines $2, \dots, i - 1$ keep their times on $J$ and get constants $a_2 < \dots < a_m$ on the other jobs, and machines $i, \dots, m$ are unchanged (Definition 4.1, with $\delta$ and the $a_{i'}$ chosen small relative to $t$ and the decisiveness constant). It proves, by induction on $|J|$ and, for fixed $J$, downward on $i$, that machine 1 receives all jobs in every $(J, i)$-projection, using weak monotonicity, anonymity on tie-free instances and decisiveness; since an $(N, i)$-projection of $t$ is $t$ itself, item 1 follows.

This result concerns only anonymous mechanisms and predates the unrestricted lower bound of Christodoulou, Koutsoupias and Kovács, which gives ratio $n$ for the makespan of every deterministic truthful mechanism on $n$ machines but requires many tasks. Beyond the unrestricted makespan bound, the anonymous theorem gives the structural statement 1, a witness with only $n = m$ jobs, and the $\ell_p$ and completion-time bounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Deterministic allocation rules for unrelated-machine scheduling with positive processing times, and truthfulness in dominant strategies.
- Weak monotonicity of truthful allocation rules and its two consequences for lowering and raising a machine's times.
- Anonymity on tie-free instances and decisiveness, with the proof that approximation rules for the three objectives are decisive.
- The projection construction and the double induction proving that machine 1 receives every job of an ordered instance.

## Depends on

- [Truthful scheduling rules are weakly monotone](truthful-scheduling-on-unrelated-machines/is-weakly-monotone-of-is-truthful.md)
- [Vickrey–Clarke–Groves theorem](../vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md)

## Proof depends on

- [Truthful scheduling rules are weakly monotone](truthful-scheduling-on-unrelated-machines/is-weakly-monotone-of-is-truthful.md)
- [Vickrey–Clarke–Groves theorem](../vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md)

## Sources

- Itai Ashlagi, Shahar Dobzinski and Ron Lavi, "Optimal Lower Bounds for Anonymous Scheduling Mechanisms", *Mathematics of Operations Research* 37(2), 2012, 244–258, [https://doi.org/10.1287/moor.1110.0534](https://doi.org/10.1287/moor.1110.0534) (Definitions 2.1–2.5, Proposition 2.1, Claim 2.1, Theorem 3.1, Proposition 3.1 and Definition 4.1, read in the authors' final manuscript, [https://hdl.handle.net/1721.1/87602](https://hdl.handle.net/1721.1/87602)).
- Itai Ashlagi, Shahar Dobzinski and Ron Lavi, "An optimal lower bound for anonymous scheduling mechanisms", *Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009)*, 2009, 169–176, [https://doi.org/10.1145/1566374.1566399](https://doi.org/10.1145/1566374.1566399) (conference version).
