# Roughgarden: Stackelberg scheduling strategies on parallel machines

When a leader routes a fraction α of the jobs on parallel machines and the rest choose machines selfishly given the leader's load, the Largest Latency First strategy keeps total latency within 1/α of optimal, within 4/(3 + α) for affine latencies, and computing an optimal strategy is NP-hard.

**Theorem (Roughgarden, 2004).** A set $M$ of $m$ machines has latency functions $\ell_i$ that are nonnegative, continuous and nondecreasing, with $x \ell_i(x)$ convex. Jobs arrive at total rate $r > 0$; an assignment is $x \in \mathbb R^m_{\ge 0}$ with $\sum_i x_i = r$, and its cost is $C(x) = \sum_i x_i \ell_i(x_i)$. In a Stackelberg instance $(M, r, \alpha)$ with $\alpha \in (0, 1)$, a leader first chooses a strategy $s \in \mathbb R^m_{\ge 0}$ with $\sum_i s_i = \alpha r$; the followers then form an assignment $t$ of the remaining rate $(1 - \alpha) r$ that is a Wardrop equilibrium for the residual latencies $\tilde\ell_i(y) = \ell_i(s_i + y)$, so every machine with $t_i > 0$ has minimum residual latency $\ell_i(s_i + t_i)$. The cost of $s$ is $C(s + t)$, which includes the leader's own jobs and is the same for every induced equilibrium $t$. The *Largest Latency First* (LLF) strategy takes an optimal assignment $x^*$ of $(M, r)$, orders the machines so that $\ell_1(x^*_1) \le \cdots \le \ell_m(x^*_m)$ (ties in this order, and the choice of $x^*$ when the optimum is not unique, are arbitrary), and assigns $s_i = x^*_i$ to the machines of largest latency in turn, from machine $m$ downward, until the leader's rate $\alpha r$ is used up, the last of them possibly only partly.

1. If $s$ is an LLF strategy inducing $t$, then $C(s + t) \le \frac1\alpha C(x^*)$.
2. If every latency is affine, $\ell_i(x) = a_i x + b_i$ with $a_i, b_i \ge 0$, then $C(s + t) \le \frac{4}{3 + \alpha} C(x^*)$ for every LLF strategy $s$; and in this case an LLF strategy is computable in $O(m^2)$ time.
3. Given an instance with affine latencies with rational coefficients, a rational $\alpha$ and a rational bound $K$, deciding whether some Stackelberg strategy induces an assignment of cost at most $K$ is NP-hard, already for $\alpha = 1/4$; hence computing an optimal Stackelberg strategy is NP-hard.

## Expansion

Both guarantees are proved by induction on the number of machines, after scaling to $r = 1$. In item 1, let $L$ be the common latency of the machines used by the followers. If some machine receives no follower jobs, the machines split into those with $t_i = 0$, which carry only leader jobs and cost at least their load times $L$, and those with $t_i > 0$; on the latter the restriction of $x^*$ is optimal and the restriction of $s$ is again an LLF strategy, so the induction hypothesis applies with a smaller leader fraction. If the LLF strategy saturates the machine of largest optimal latency, some induced equilibrium leaves that machine to the leader, because the followers can be moved to machines whose latencies are locally constant; otherwise all machines carry follower jobs and a direct comparison with $x^*$ gives the bound. Item 2 uses the closed forms of equilibria and optima for affine latencies and a more delicate inductive step.

For item 3 the reduction is from the NP-hard variant of Partition asking for a subset of integers $a_1, \dots, a_n$ with sum one third of the total $A$. It uses $n + 1$ machines with latencies $x/a_i + 4$ and $3x/A$, rate $2A$ and $\alpha = \frac14$; some strategy induces cost at most $\frac{35}{4} A$ exactly when the partition exists. As $\alpha \to 0$ the bound of item 2 tends to the $\frac43$ bound for affine latencies without a leader.

Key unstated prerequisites needed before this node is ready for formalization:

- Wardrop equilibria on parallel machines and their essential uniqueness, and induced equilibria for the residual latencies $\ell_i(s_i + y)$.
- The characterization of optimal assignments by equal marginal costs $\ell_i(x_i) + x_i \ell_i'(x_i)$ for convex $x \ell_i(x)$, and their polynomial-time computation.
- The inductive arguments for the LLF guarantees, including the evacuation lemma for a saturated machine.
- NP-hardness of the one-third Partition variant and the cost computation in the reduction.

## Depends on

- [Wardrop equilibrium](is-wardrop.md)
- [Price of anarchy 4/3 for affine latencies](cost-le-of-affine.md)

## Proof depends on

- [Wardrop equilibrium](is-wardrop.md)
- [Price of anarchy 4/3 for affine latencies](cost-le-of-affine.md)
- [Existence of Wardrop equilibria](exists-is-wardrop.md)

## Sources

- Tim Roughgarden, "Stackelberg Scheduling Strategies", *SIAM Journal on Computing* 33(2), 2004, 332–350, [https://doi.org/10.1137/S0097539701397059](https://doi.org/10.1137/S0097539701397059) (main theorems, stated in the abstract).
- Tim Roughgarden, "Stackelberg Scheduling Strategies", preprint dated October 25, 2001, author's website, [https://timroughgarden.org/papers/stack_old.pdf](https://timroughgarden.org/papers/stack_old.pdf) (Section 2 with Definitions 2.6 and 2.7 and Lemmas 2.8 and 2.9; Section 3.2 for the LLF strategy; Lemma 4.1 and Theorem 4.2; Corollary 5.3 and Theorem 5.5; Theorem 6.1).
