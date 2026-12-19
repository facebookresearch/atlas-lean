# Deterministic Minsky machines and transition runs

**Definition.** A *deterministic Minsky machine* (two-counter machine in the transition-word formulation of Bednarczyk and Michaliszyn) is a triple $\mathcal{A} = (Q, q_0, \delta)$ consisting of a finite set of states $Q$, a distinguished initial state $q_0 \in Q$, and a total transition function

$$
\delta : Q \times \{0, +\}^2 \to \{-1, 0, 1\}^2 \times (Q \setminus \{q_0\})
$$

such that whenever $\delta(q, f, s) = (\bar f, \bar s, q')$:

1. $\bar f = -1$ implies $f = +$;
2. $\bar s = -1$ implies $s = +$;
3. $q \ne q'$ (the machine never enters the same state in two consecutive steps).

A *run* of $\mathcal{A}$ is a nonempty finite word

$$
w \in \bigl(Q \times \{0, +\}^2 \times \{-1, 0, 1\}^2 \times (Q \setminus \{q_0\})\bigr)^+
$$

such that, writing the $i$-th letter ($0 \le i < |w|$) as $w_i = (q^i, f^i, s^i, \bar f^i, \bar s^i, q_N^i)$, all four of the following conditions hold:

1. **(P1)** $q^0 = q_0$ and $f^0 = s^0 = 0$;
2. **(P2)** for every $0 \le i < |w|$, $\delta(q^i, f^i, s^i) = (\bar f^i, \bar s^i, q_N^i)$;
3. **(P3)** for every $0 \le i < |w| - 1$, $q_N^i = q^{i+1}$;
4. **(P4)** for every $0 \le i < |w|$, $f^i = 0$ if and only if $\sum_{j=0}^{i-1} \bar f^j = 0$ (and $f^i = +$ otherwise), and $s^i = 0$ if and only if $\sum_{j=0}^{i-1} \bar s^j = 0$ (and $s^i = +$ otherwise), with the empty sum at $i = 0$ equal to $0$.

The machine $\mathcal{A}$ *reaches* a state $q \in Q$ if there exists a run $w$ of $\mathcal{A}$ having some letter $w_i$ whose last coordinate $q_N^i$ equals $q$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 4, paragraph *Minsky machines*, p. 89 (Section 4 of arXiv:2007.01233v4).
