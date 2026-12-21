# Best-response dynamics in matroid congestion games converge fast

Let `G` be a matroid
congestion game (`IsMatroidGame G M`) with `n` players and `m` resources, whose matroids `M i`
have rank at most `rk`. Then:

1. every sequence of best-response moves `s 0 → s 1 → ⋯ → s L` has `L ≤ n² m rk`;
2. if all resources have the same delay function, every such sequence has `L ≤ n² rk`;
3. a profile from which no best-response move starts is a pure Nash equilibrium.

The delays are arbitrary real functions of the load.

Ackermann, Röglin and Vöcking's version (Theorem 2.5): for natural-number delays, in a matroid
congestion game players reach a Nash equilibrium after at most `n² m rk(Γ)` best responses, and
after at most `n² rk(Γ)` with identical delay functions, where `rk(Γ)` is the largest rank of
the players' matroids.

## Sources

- H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of 18 December 2007 (the version read): Theorem 2.5.
