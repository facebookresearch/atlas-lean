# Minimal backward equation for a countable CTMC

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$ and $p_{ij}(t)=\mathbb P_i(X_t=j)$ the transition entries of its [minimal chain](jump-and-holding-time-construction-for-minimal-ctmcs.md), restricted to $I$. Write $q_i=-q_{ii}$. The entries are differentiable for $t>0$ with right derivatives at zero and satisfy

$$p'_{ij}(t)=\sum_{k\in I}q_{ik}p_{kj}(t),\qquad p_{ij}(0)=\delta_{ij}.$$

They are the minimal nonnegative solution: among all entrywise nonnegative families differentiable on $[0,\infty)$ (with a right derivative at zero) and satisfying the backward equation for every $t\ge0$ with $P(0)=I$, $p$ is least at every entry and time. No non-explosion assumption is needed. Nonemptiness is retained from the original statement; the proof compares entries for supplied states and does not need a distinguished initial state.

## Sources

- C. Goldschmidt, [*SB3.1 Applied Probability*](https://courses.maths.ox.ac.uk/course/view.php?id=4409), Hilary Term 2021 notes, Theorem 4.15, pp. 18–19 (first-jump decomposition and minimality).
- J. R. Norris, [*Markov Chains*](https://www.statslab.cam.ac.uk/~jrn10//Markov/) (1997), §2.8 (backward equation).
  See [Theorems 2.8.3–2.8.4, pp. 85–87](https://www.statslab.cam.ac.uk/~jrn10/Markov/s28.pdf#page=3). Equation (2.1) conditions on the first holding time; (2.4) truncates at a finite number of jumps.
