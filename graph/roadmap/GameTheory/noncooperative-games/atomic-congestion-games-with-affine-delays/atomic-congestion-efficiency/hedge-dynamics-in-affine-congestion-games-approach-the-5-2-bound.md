# Hedge dynamics in affine congestion games approach the 5/2 bound

Consider an atomic [congestion game](../../potential-games/congestion-game.md) with finitely many players and resources, in which player $i$ has a finite nonempty set $S_i$ of strategies and every resource $e$ has a nonnegative affine latency $d_e(k) = a_e k + b_e$ with $a_e, b_e \ge 0$; let $C(s)$ be the [social cost](../../no-regret-dynamics/social-cost.md) of a profile $s$. Let $M > 0$ bound the player costs, $c_i(s) \in [-M, M]$ for every player $i$ and profile $s$, and let $T \ge 1$. Suppose every player $i$ runs [Hedge](../../no-regret-dynamics/learning-dynamics-in-games/hedge-multiplicative-weights-dynamics-in-a-finite-game.md) on the costs $c_i$ for $T$ rounds with learning rate $\eta_i = \sqrt{\ln |S_i| / T}/M$ when $|S_i| \ge 2$, and with any positive learning rate when $|S_i| = 1$. Then, for the time-averaged outcome distribution, the average over the rounds $t = 0, \dots, T - 1$ of the product of the players' mixed strategies in round $t$, the expected social cost is at most

$$
\tfrac52\, C(s^*) + 3 M \sum_i \sqrt{\ln |S_i| / T}
$$

for every profile $s^*$.

## Sources

- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, Lecture 17, §2.2 and the proof of Theorem 2.1 in §2.3 (pp. 4–7), <https://theory.stanford.edu/~tim/f13/l/l17.pdf>. The lecture states the regret bound $2\sqrt{\ln n / T}$ for the multiplicative weights update $w(a)(1 - \varepsilon)^{c(a)}$ with costs in $[0, 1]$; the regret bound for the Hedge update $w(a) e^{-\eta c(a)}$ used here is derived here.
- Tim Roughgarden, "Intrinsic Robustness of the Price of Anarchy", Journal of the ACM 62(5) (2015), Article 32; numbering of the author's version of 14 July 2015, <https://theory.stanford.edu/~tim/papers/robust.pdf>: Example 2.5 (p. 6), Theorem 3.3 with inequality (25) (p. 14) and Remark 3.4 (p. 15), which extends the theorem from sequences of pure outcomes to sequences of distributions on outcomes.
