# Exponential simulation of and-branching two-counter machines

Let $\mathtt{M} = (\mathtt{R}_2, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $2$-counter machine](and-branching-counter-machines.md) and let $K > 1$ be an integer. The *exponential simulation* $\mathtt{M}_K = (\mathtt{R}_3, \mathtt{Q}_K, \mathtt{P}_K, q_F)$ is a $3$-ACM with registers $\mathtt{R}_3 = \{\mathtt{r}_1, \mathtt{r}_2, \mathtt{r}_3\}$ and a fresh final state $q_F$, built from the following subprograms (with pairwise disjoint fresh internal state sets).

**Zero-test submachine.** Let $\varnothing = (\mathtt{R}_3, \mathtt{Q}_\varnothing, \mathtt{P}_\varnothing, q_F)$ have states $\mathtt{Q}_\varnothing = \{z_1, z_2, z_3, q_F\}$ and nine instructions: $\varnothing_j^i : z_i \mathtt{r}_j \leq z_i$ for $i, j \in \{1, 2, 3\}$ with $i \neq j$, and $\varnothing_F^i : z_i \leq q_F \vee q_F$ for $i \in \{1, 2, 3\}$. Its computation relation is denoted $\leq_\varnothing$. For any subprogram $\mathcal{P}$ with computation relation $\leq_{\mathcal{P}}$, define $\mathtt{C} \sqsubseteq_{\mathcal{P}} \mathtt{C}'$ on configurations when $\mathtt{C} \leq_{\mathcal{P}} \mathtt{C}' \vee u$ for some $u$ that is either $\bot$ or lies in $\mathrm{Acc}(\varnothing)$ (for a single instruction $p$, write $\sqsubseteq_{\{p\}}$ with $\leq^p$ in place of $\leq_{\mathcal{P}}$).

**Transfer program.** For an active register $\mathtt{r} \in \{\mathtt{r}_1, \mathtt{r}_2\}$, the transfer program $\mathtt{T}_{\mathtt{r}}$ has fresh states $\mathtt{Q}_{\mathtt{T}_{\mathtt{r}}} = \{t_0, t_1\}$ and instructions $T_- : t_0 \mathtt{r}_3 \leq t_1$ and $T_+ : t_1 \leq t_0 \mathtt{r}$.

**Multiplication program.** For an increment instruction $p : q_{\mathrm{in}} \leq q_{\mathrm{out}} \mathtt{r}_i$ ($i \in \{1, 2\}$), the program $\times(p)$ has fresh states $\mathtt{Q}_{\times(p)} = \{a_0, \dots, a_K\} \cup \mathtt{Q}_{\mathtt{T}_{\mathtt{r}_i}}$ (labeled by $p$ to stay disjoint across instructions) and instructions consisting of $+_m : a_{m-1} \leq a_m \mathtt{r}_3$ ($1 \leq m \leq K$), $\times_{\mathrm{loop}} : a_K \mathtt{r}_i \leq a_0$, the instructions of $\mathtt{T}_{\mathtt{r}_i}$, and the three zero-test boundary instructions

$$
\times_{\mathrm{in}} : q_{\mathrm{in}} \leq a_K \vee z_3, \qquad \times_{\mathtt{T}} : a_K \leq t_0 \vee z_i, \qquad \times_{\mathrm{out}} : t_0 \leq q_{\mathrm{out}} \vee z_3.
$$

**Division program.** For a decrement instruction $p : q_{\mathrm{in}} \mathtt{r}_i \leq q_{\mathrm{out}}$ ($i \in \{1, 2\}$), the program $\div(p)$ has fresh states $\mathtt{Q}_{\div(p)} = \{s_0, \dots, s_K\} \cup \mathtt{Q}_{\mathtt{T}_{\mathtt{r}_i}}$ (labeled by $p$) and instructions consisting of $-_m : s_{m-1} \mathtt{r}_i \leq s_m$ ($1 \leq m \leq K$), $\div_{\mathrm{loop}} : s_K \leq s_0 \mathtt{r}_3$, the instructions of $\mathtt{T}_{\mathtt{r}_i}$, and

$$
\div_{\mathrm{in}} : q_{\mathrm{in}} \leq s_0 \vee z_3, \qquad \div_{\mathtt{T}} : s_0 \leq t_0 \vee z_i, \qquad \div_{\mathrm{out}} : t_0 \leq q_{\mathrm{out}} \vee z_3.
$$

**End program and assembly.** The end program has fresh state $\mathtt{Q}_F = \{c_F\}$ and instructions $\mathtt{P}_F = \{F_1 : q_f \mathtt{r}_1 \leq c_F,\; F_2 : c_F \mathtt{r}_2 \leq q_F\}$. Splitting $\mathtt{P} = \mathtt{P}_+ \cup \mathtt{P}_- \cup \mathtt{P}_\vee$ into increment, decrement, and fork instructions, the $3$-ACM $\mathtt{M}_K = (\mathtt{R}_3, \mathtt{Q}_K, \mathtt{P}_K, q_F)$ has state set $\mathtt{Q}_K$ equal to the disjoint union of $\mathtt{Q}$, $\mathtt{Q}_\varnothing$, $\mathtt{Q}_F$, $\mathtt{Q}_{\times(p)}$ ($p \in \mathtt{P}_+$), and $\mathtt{Q}_{\div(p)}$ ($p \in \mathtt{P}_-$), and instruction set $\mathtt{P}_K$ equal to the disjoint union of $\mathtt{P}_\vee$, $\mathtt{P}_\varnothing$, $\mathtt{P}_F$, $\mathtt{P}_{\times(p)}$ ($p \in \mathtt{P}_+$), and $\mathtt{P}_{\div(p)}$ ($p \in \mathtt{P}_-$).

**Exponential configuration encoding.** For a configuration $\mathtt{C} = q \mathtt{r}_1^n \mathtt{r}_2^m \in \mathtt{Conf}(\mathtt{M})$, its encoded configuration in $\mathtt{M}_K$ is $\mathtt{C}_K := q \mathtt{r}_1^{K^n} \mathtt{r}_2^{K^m}$ (with auxiliary register $\mathtt{r}_3$ empty).

## Depends on

- [And-branching counter machines](and-branching-counter-machines.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Sections 7.1–7.3 of arXiv:2005.00645v1.
