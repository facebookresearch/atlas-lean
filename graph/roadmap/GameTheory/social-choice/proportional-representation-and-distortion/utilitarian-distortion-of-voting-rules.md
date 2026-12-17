# Boutilier et al.: optimal social choice with unit-sum utilities

When voters have unit-sum cardinal utilities but report only rankings, some randomized voting rule has utilitarian distortion $O(\sqrt m \log^* m)$ on every ranking profile, some profile forces distortion $\Omega(\sqrt m)$ on every randomized rule, and the profile-wise optimal randomized rule is computable by linear programming.

**Theorem (Boutilier, Caragiannis, Haber, Lu, Procaccia and Sheffet, 2015).** Let $A$ be a set of $m \ge 2$ alternatives and $N$ a set of $n \ge 1$ agents with utilities $u_i : A \to \mathbb R_{\ge 0}$ satisfying $\sum_{a \in A} u_i(a) = 1$. A ranking $\sigma_i$ is *consistent* with $u_i$ if $u_i(a) > u_i(a')$ implies that $\sigma_i$ ranks $a$ above $a'$; alternatives of equal utility may be ordered either way. For a ranking profile $\sigma$ let $p^{-1}(\sigma)$ be the set of unit-sum utility profiles $u$ with each $\sigma_i$ consistent with $u_i$, and $\mathrm{sw}(a, u) = \sum_i u_i(a)$. A randomized social choice function $f$ maps each ranking profile to a probability distribution on $A$, and its *distortion* on $\sigma$ is

$$
\mathrm{dist}(f, \sigma) = \sup_{u \in p^{-1}(\sigma)} \frac{\max_{a \in A} \mathrm{sw}(a, u)}{\mathbb E[\mathrm{sw}(f(\sigma), u)]}.
$$

with a ratio whose denominator is $0$ read as $+\infty$ (the numerator is at least $n/m > 0$).

1. If $n \ge \sqrt m$, there is a ranking profile $\sigma$ such that $\mathrm{dist}(f, \sigma) = \Omega(\sqrt m)$ for every randomized social choice function $f$.
2. There is a randomized social choice function $f$ with $\mathrm{dist}(f, \sigma) = O(\sqrt m \cdot \log^* m)$ for every $n$ and every ranking profile $\sigma$.
3. The randomized social choice function that, on every profile $\sigma$, minimizes $\mathrm{dist}(f, \sigma)$ is computable in polynomial time.

A simpler rule already attains distortion at most $2 \sqrt{m(\ln m + 1)}$: with probability $\tfrac12$ choose a uniformly random alternative, and with probability $\tfrac12$ choose each alternative $a$ with probability proportional to its *harmonic score* $\sum_i 1/\mathrm{pos}_{\sigma_i}(a)$, where $\mathrm{pos}_{\sigma_i}(a) \in \{1, \dots, m\}$ is the position of $a$ in $\sigma_i$.

These bounds concern utilitarian welfare with unit-sum utilities and arbitrary ranking profiles; they are distinct from distortion bounds for metric costs, where voters' costs are distances in a common metric space.

## Expansion

The lower bound splits the agents into $\sqrt m$ equal groups, group $k$ ranking $a_k$ first; some $a_{k^*}$ is chosen with probability at most $1/\sqrt m$, and utilities that put all of group $k^*$'s utility on $a_{k^*}$ and spread every other agent's utility uniformly make $a_{k^*}$'s welfare of order $n / \sqrt m$ while every other alternative has welfare at most $n/m$. The simpler upper bound uses $u_i(a) \le 1/\mathrm{pos}_{\sigma_i}(a)$, true because the alternatives ranked above $a$ have at least $a$'s utility and the utilities sum to $1$; hence welfare is bounded by harmonic score, and the harmonic scores sum to at most $n(\ln m + 1)$, so either the welfare-optimal alternative has a large harmonic score or the uniform part already gives a $\sqrt{m(\ln m + 1)}$ guarantee. The $O(\sqrt m \log^* m)$ rule refines this through an iterated argument proved in the source's appendix. Computability of the optimal rule follows from linear-programming duality: for each candidate optimum $a^*$, distortion at most $1/\beta$ over the utility profiles in which $a^*$ is optimal is equivalent to the feasibility of an explicit system of linear inequalities in the selection probabilities.

Key unstated prerequisites needed before this node is ready for formalization:

- Unit-sum utility profiles, consistency of rankings with ties in utility, and distortion as a supremum over consistent utility profiles.
- Harmonic scores and the bound $u_i(a) \le 1/\mathrm{pos}_{\sigma_i}(a)$.
- The iterated-logarithm analysis of the improved rule.
- Linear-programming duality for the characterization of distortion at most $1/\beta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Craig Boutilier, Ioannis Caragiannis, Simi Haber, Tyler Lu, Ariel D. Procaccia and Or Sheffet, "Optimal social choice functions: a utilitarian view", Artificial Intelligence 227 (2015), 190–213, [https://doi.org/10.1016/j.artint.2015.06.003](https://doi.org/10.1016/j.artint.2015.06.003) (Section 2 for consistency of rankings; Section 3: Assumption 3.1, Theorem 3.2, Theorem 3.3 with the simpler harmonic-score rule and its proof, Theorem 3.4 and Lemma 3.5; Appendix A for the proof of Theorem 3.3).
