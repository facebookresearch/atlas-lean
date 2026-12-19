# Matroid congestion games converge in polynomially many best responses

Let $G$ be a [congestion game](../../potential-games/congestion-game.md) with $n$ players and $m$ resources, whose delays are arbitrary real functions of the load, and let it be a [matroid congestion game](../../../not-yet-classified/part-02/matroid-congestion-game/is-matroid-game.md): for each player $i$ there is a matroid $M_i$ on the resources whose bases are exactly the resource sets of $i$'s strategies. Let every $M_i$ have rank at most $\mathrm{rk}$. Then:

1. every sequence $s_0 \to s_1 \to \dots \to s_L$ of [best-response moves](../../../not-yet-classified/part-02/matroid-congestion-game/best-response-move.md) has $L \le n^2 m\, \mathrm{rk}$;
2. if all resources have the same delay function, every such sequence has $L \le n^2\, \mathrm{rk}$;
3. a profile from which no best-response move starts is a [pure Nash equilibrium](../../potential-games/is-pure-nash.md).

## Related topics

- [Non-matroid strategy spaces admit exponentially long best-response sequences](../../../not-yet-classified/part-02/matroid-congestion-game/exists-exponential-best-response-sequenc.md): there is a constant $C$ such that, for every nonempty anti-chain $F$ of subsets of a finite set $R$ that is not the set of bases of a matroid on $R$, and every $n \ge 1$, some congestion game with $4n$ players, each with a strategy space isomorphic to $F$, at most $C n |R|$ resources and natural-number delays nondecreasing in the load, has a sequence of $2^n$ best-response moves.

## Sources

- H. Ackermann, H. Röglin, B. Vöcking, "On the Impact of Combinatorial Structure on Congestion Games", Journal of the ACM 55(6) (2008), 1–22; FOCS 2006; locators follow the authors' version of 18 December 2007: Theorem 2.5, stated there for natural-number delays; the bounds for real delays are derived here. Theorem 3.1 and Corollary 3.2 give the converse in the related topic above.
