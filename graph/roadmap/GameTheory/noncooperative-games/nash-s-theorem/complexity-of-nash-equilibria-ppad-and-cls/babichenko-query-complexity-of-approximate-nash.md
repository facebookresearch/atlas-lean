# Babichenko: approximate well-supported Nash equilibria need exponentially many payoff queries

For $n$-player games with two actions per player and payoffs in $[0, 1]$, every randomized algorithm that queries pure action profiles needs $2^{\Omega(n)}$ queries to find an $\varepsilon$-well-supported Nash equilibrium for a fixed small constant $\varepsilon$, even if it only has to succeed with probability $2^{-\Omega(n)}$.

**Theorem (Babichenko, 2016).** For $n \ge 1$ and $m \ge 2$ let $\mathrm{WSN}(n, m, \varepsilon)$ be the following query problem. The input is an $n$-player game $u = (u_i)_{i=1}^n$ in which every player has $m$ actions and payoffs $u_i : A \to [0, 1]$ on the set $A$ of action profiles. A query is a pure action profile $a \in A$, and its answer is the whole payoff vector $u(a) = (u_1(a), \dots, u_n(a))$. The output must be an $\varepsilon$-well-supported Nash equilibrium: a mixed profile $x = (x_i)_{i=1}^n$ such that every action played with positive probability by any player $i$ earns at least $\mathrm{br}_i(x) - \varepsilon$ against $x_{-i}$, where $\mathrm{br}_i(x)$ is $i$'s best-reply value against $x_{-i}$. For a probability $p$, let $\mathrm{QC}_p$ be the least $T$ such that some randomized algorithm making at most $T$ queries on every input outputs a correct answer with probability at least $p$ on every input. Then (Theorem 2) there are constants $c_1, c_2, \varepsilon > 0$ (the proof gives $c_1 = c_2 = 1/22170$ and $\varepsilon = 1/(14 \cdot 10^6)$) such that, with $p = 2^{-c_1 n}$,

$$
\mathrm{QC}_p\bigl(\mathrm{WSN}(n, 2, \varepsilon)\bigr) \ge 2^{c_2 n}.
$$

The bound transfers to the expected number of queries as follows. If an algorithm makes at most $q$ queries in expectation on every input and succeeds with probability at least $s \gt p$ on every input, then stopping it after $q/(s - p)$ queries loses at most $s - p$ of success probability, by Markov's inequality, so $q/(s - p) \ge 2^{c_2 n}$, that is, $q \ge (s - p)\,2^{c_2 n}$. The source's Remark 1 truncates at $2q$ for an algorithm succeeding with probability $2p$; that step is valid when $q$ bounds the expected number of queries conditioned on success, but not for an unconditional expectation, since the successful runs may all lie in a branch of probability $2p$ that makes $q/(2p)$ queries. For the fixed larger number $m = 3609$ of actions and a fixed constant $\varepsilon > 0$, the bound is $2^{n/6}$ up to polynomial factors, with success probability $p = 3 \cdot 2^{-n/6}$ (Theorem 1). In contrast, approximate correlated equilibria can be found with polynomially many queries by regret minimization.

## Expansion

The proof has three steps. First, for every Lipschitz map $f$ of the $n$-dimensional cube a $2n$-player game $u(f)$ is built from imitation-type payoffs so that every approximate well-supported Nash equilibrium of $u(f)$ yields an approximate fixed point of $f$ (Section 4.1.1). Second, the construction of Hirsch, Papadimitriou and Vavasis turns every simple path on the $n$-dimensional hypercube into a map whose approximate fixed points lie near the end of the path. Third, extending an argument of Hart and Nisan, finding the end of a random simple path on the hypercube is shown to require exponentially many queries even for randomized algorithms with exponentially small success probability. For binary actions (Theorem 2), each player with $m$ actions is replaced by $m$ agents with two actions each, and the reduction is adapted so that approximate equilibria of the binary game still encode approximate fixed points.

Key unstated prerequisites needed before this node is ready for formalization:

- The query model for randomized algorithms, the measures $\mathrm{QC}_p$ and their expected-cost variants, and the relation in Remark 1.
- The game $u(f)$ associated with a Lipschitz map and the correspondence between its approximate well-supported equilibria and approximate fixed points of $f$.
- The Hirsch–Papadimitriou–Vavasis map attached to a simple path on the hypercube, with the properties (P1)–(P3).
- The randomized query lower bound for finding the end of a random simple path on the hypercube.
- The splitting of an $m$-action player into $m$ binary-action agents.

## Depends on

- [Nash's theorem](../exists-is-mixed-nash.md)

## Proof depends on

- [Nash's theorem](../exists-is-mixed-nash.md)

## Sources

- Yakov Babichenko, "Query complexity of approximate Nash equilibria", *Journal of the ACM* 63(4), 2016, Article 36, [https://doi.org/10.1145/2908734](https://doi.org/10.1145/2908734) (main result, stated in the abstract).
- Yakov Babichenko, "Query complexity of approximate Nash equilibria", [arXiv:1306.6686v3](https://arxiv.org/abs/1306.6686v3) (Section 2.1 and Remark 1 for the query model; Section 2.2 for well-supported equilibria; Section 3.1, Theorems 1 and 2 and the outline of the proof; Section 4 for the proofs).
