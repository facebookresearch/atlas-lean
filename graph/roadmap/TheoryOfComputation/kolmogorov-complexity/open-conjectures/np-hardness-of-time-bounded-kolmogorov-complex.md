# NP-hardness of time-bounded Kolmogorov complexity

Is computing time-bounded Kolmogorov complexity NP-hard? The question asks whether every language in NP reduces in deterministic polynomial time to MINKT, which asks whether a string has a program of length at most $s$ that prints it within $t$ steps, or to MKtP, its analogue for Levin's $Kt$.

Fix an efficient universal multitape Turing machine $U$ with a binary program tape and a write-only output tape: for every multitape machine $M$ there are a string $d_M$ and a constant $c_M$ such that, whenever $M$ on input $p$ halts within $t \ge 2$ steps with output $y$, $U$ on input $d_M p$ halts within $c_M t \log_2 t$ steps with output $y$. Say that $U(p)$ outputs $x$ within $t$ steps when $U$ on input $p$ halts within $t$ steps with exactly $x$ on its output tape. For $x \in \{0,1\}^*$ and $t \in \mathbb{N}$, let $K^t(x)$ be the minimum of $|p|$ over programs $p$ such that $U(p)$ outputs $x$ within $t$ steps, with $K^t(x) = +\infty$ when no program qualifies; and let $Kt(x)$ be the minimum of $|p| + \lceil \log_2 \tau \rceil$ over programs $p$ and integers $\tau \ge 1$ such that $U(p)$ outputs $x$ within $\tau$ steps, which is always finite since $U$ can print any $x$ from a description of $x$. The questions below are posed for a fixed $U$ of this kind, following Ko, Allender et al. and Hirahara. Then

$$
\mathrm{MINKT} = \{(x, 1^t, 1^s) : K^t(x) \le s\}, \qquad \mathrm{MKtP} = \{(x, 1^s) : Kt(x) \le s\} .
$$

$\mathrm{MINKT}$ is in $\mathsf{NP}$ (Ko), and $\mathrm{MKtP}$ is in $\mathsf{EXP}$.

**Questions.** (a) Is $\mathrm{MINKT}$ $\mathsf{NP}$-hard under deterministic polynomial-time many-one reductions, hence $\mathsf{NP}$-complete? (b) Is $\mathrm{MKtP}$ $\mathsf{NP}$-hard under deterministic polynomial-time many-one reductions?

## Depends on

- [Time-bounded Kolmogorov complexity K^t and Levin's Kt](../time-bounded-kolmogorov-complexity/time-bounded-kolmogorov-complexity-and-levin-kt.md)
- [The time-bounded Kolmogorov complexity problem MINKT](../time-bounded-kolmogorov-complexity/the-minkt-problem.md)
- [The minimum Kt problem MKtP](../time-bounded-kolmogorov-complexity/the-minimum-kt-problem.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

- A deterministic polynomial-time reduction from SAT to $\mathrm{MINKT}$, or to $\mathrm{MKtP}$, would settle the corresponding question positively.
- A proof that no such reduction exists would imply $\mathsf{P} \ne \mathsf{NP}$, because if $\mathsf{P} = \mathsf{NP}$ every language with both a yes-instance and a no-instance is $\mathsf{NP}$-hard under polynomial-time many-one reductions.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Ko gives oracles relative to which $\mathrm{MINKT}$ is $\mathsf{NP}$-complete and oracles relative to which it is not. The partial-string variant $\mathrm{MINKT}^*$ is $\mathsf{NP}$-hard under randomized reductions (Hirahara; see [Hirahara: MINKT* is NP-hard under randomized reductions](../time-bounded-kolmogorov-complexity/hirahara-minkt-star-np-hard.md)). The set of $Kt$-random strings is complete for $\mathsf{EXP}$ under non-uniform truth-table reductions (Allender, Buhrman, Koucký, van Melkebeek and Ronneburger; see [Sets of random strings are hard for EXP and PSPACE](../../circuit-complexity/meta-complexity-and-circuit-minimization/reductions-to-mcsp-and-mktp/random-string-oracles-are-hard-for-exp-and-pspace.md)), and under cryptographic assumptions gap versions of time-bounded Kolmogorov complexity are not $\mathsf{NP}$-hard under Levin reductions (Mazor and Pass).

## Sources

- K.-I. Ko, "On the complexity of learning minimum time-bounded Turing machines", *SIAM Journal on Computing* 20(5) (1991), 962–986.
- E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek and D. Ronneburger, "Power from random strings", *SIAM Journal on Computing* 35(6) (2006), 1467–1493, https://doi.org/10.1137/050628994.
- S. Hirahara, "Non-black-box worst-case to average-case reductions within NP", *59th Annual Symposium on Foundations of Computer Science (FOCS 2018)*, 247–258, https://doi.org/10.1109/FOCS.2018.00032.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090 (efficient universal Turing machines).
- S. Hirahara, "NP-hardness of learning programs and partial MCSP", *63rd Annual Symposium on Foundations of Computer Science (FOCS 2022)*, 968–979, https://doi.org/10.1109/FOCS54457.2022.00095.
- Y. Liu and R. Pass, "On one-way functions and Kolmogorov complexity", *61st Annual Symposium on Foundations of Computer Science (FOCS 2020)*, 1243–1254, https://doi.org/10.1109/FOCS46700.2020.00118.
- N. Mazor and R. Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, https://doi.org/10.4230/LIPIcs.CCC.2024.36.
