# Christodoulou–Koutsoupias–Kovács: proof of the Nisan–Ronen conjecture

No deterministic mechanism that is truthful in dominant strategies for scheduling tasks on n unrelated machines to minimize the makespan is c-approximate for any c < n; the VCG mechanism, which gives each task to a fastest machine, is n-approximate, so n is the optimal ratio.

**Theorem (Christodoulou, Koutsoupias and Kovács, 2023).** There are $n \ge 1$ machines and $m$ tasks; machine $i$ privately knows its type $t_i = (t_{i1}, \dots, t_{im}) \in \mathbb R_{\ge 0}^m$, where $t_{ij}$ is its time for task $j$. A deterministic direct mechanism $(A, P)$ maps every reported profile $b$ to an allocation $A(b)$, a partition of the tasks among the machines, and to payments $P_i(b)$; machine $i$'s utility is $P_i(b) - t_i(A_i(b))$, where $t_i(S) = \sum_{j \in S} t_{ij}$. The mechanism is truthful if reporting $t_i$ maximizes machine $i$'s utility for every report of the others. Its makespan on $t$ is $\mathrm{Mech}(t) = \max_i t_i(A_i(t))$, the optimum is $\mathrm{Opt}(t) = \min_{A} \max_i t_i(A_i)$, and it is *$c$-approximate* if $\mathrm{Mech}(t) \le c \cdot \mathrm{Opt}(t)$ for every input $t$ (with any number of tasks); when $\mathrm{Opt}(t) = 0$ this forces $\mathrm{Mech}(t) = 0$, and the lower-bound instances all have $\mathrm{Opt}(t) > 0$, so the result also holds for the ratio $\sup_{t:\, \mathrm{Opt}(t) > 0} \mathrm{Mech}(t)/\mathrm{Opt}(t)$. Then for every $n \ge 1$ and every $c < n$, no deterministic truthful mechanism for $n$ machines is $c$-approximate. No computational restriction is placed on the mechanism, so the bound is information-theoretic, and it uses truthfulness only through weak monotonicity of the allocation; anonymity or any other symmetry is not assumed. The VCG mechanism, which allocates each task to a machine of least reported time (ties broken by a fixed rule) and pays it the second-lowest time, is truthful and $n$-approximate.

## Expansion

Truthfulness implies weak monotonicity: for inputs $t = (t_i, t_{-i})$ and $t' = (t_i', t_{-i})$ with allocations $A, A'$, $\sum_j (a_{ij}(t') - a_{ij}(t))(t'_{ij} - t_{ij}) \le 0$. The proof restricts attention to instances shaped as multi-graphs, in which each task (edge) has two finite values, for the two machines it joins, analyses stars and multi-stars around a root machine, and uses the characterization of weakly monotone allocations of two tasks to two players together with a box construction and random multi-cliques; this leads to a family of nested regions whose analysis forces some instance with ratio arbitrarily close to $n$. The instances use many tasks.

The lower bound is the full Nisan–Ronen conjecture for deterministic truthful mechanisms; it supersedes the earlier lower bounds listed by the source ($2$ by Nisan and Ronen, then $2.41$, $2.61$, $2.75$, $3$, and $\Omega(\sqrt n)$), which are therefore not stated separately.

Key unstated prerequisites needed before this node is ready for formalization:

- Deterministic direct mechanisms for unrelated-machine scheduling with nonnegative times, and the makespan and approximation-ratio definitions.
- Weak monotonicity of truthful allocations and its restriction to subsets of tasks (Lemma 3 of the arXiv version).
- The characterization of weakly monotone allocations for two tasks and two players.
- Multi-star and multi-clique instance families and the box and continuity lemmas used in the induction.

## Depends on

- [Truthful scheduling rules are weakly monotone](truthful-scheduling-on-unrelated-machines/is-weakly-monotone-of-is-truthful.md)
- [Vickrey–Clarke–Groves theorem](../vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md)

## Proof depends on

- [Truthful scheduling rules are weakly monotone](truthful-scheduling-on-unrelated-machines/is-weakly-monotone-of-is-truthful.md)
- [Vickrey–Clarke–Groves theorem](../vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md)

## Sources

- George Christodoulou, Elias Koutsoupias and Annamária Kovács, "A Proof of the Nisan-Ronen Conjecture", *Proceedings of the 55th Annual ACM Symposium on Theory of Computing (STOC 2023)*, 2023, 672–685, [https://doi.org/10.1145/3564246.3585176](https://doi.org/10.1145/3564246.3585176) (main theorem).
- George Christodoulou, Elias Koutsoupias and Annamária Kovács, "A proof of the Nisan-Ronen conjecture", [arXiv:2301.11905v1](https://arxiv.org/abs/2301.11905v1) (Theorem 1 in Section 1; model and Definition 2 in Section 2; numbering of this version).
