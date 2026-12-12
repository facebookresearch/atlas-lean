# The 5/2 price of anarchy of affine congestion games is attained

Consider the three-player atomic [congestion game](../../potential-games/congestion-game.md) of Christodoulou and Koutsoupias, the [tight game](../tight-game.md): there are six resources $h_1, h_2, h_3, g_1, g_2, g_3$, a resource used by $k$ players costs each of them $k$, and player $i$, with indices taken modulo $3$, chooses between the strategies $\{h_i, g_i\}$ and $\{h_{i+1}, h_{i+2}, g_{i+1}\}$. The profile in which every player takes its second strategy is a pure Nash equilibrium, the profile in which every player takes its first strategy has the least social cost among all profiles, and the social cost of the former is exactly $5/2$ times that of the latter.

## Remarks

The source's claims beyond the statement above. Christodoulou and Koutsoupias state: "There are linear congestion games with 3 or more players with pure price of anarchy for the average social cost equal to 5/2." (Theorem 2), proved for every $N \ge 3$ with the instance in which "Player $i$ has two pure strategies: $\{h_i, g_i\}$ and $\{g_{i+1}, h_{i-1}, h_{i+1}\}$" (proof of Theorem 2). The matching upper bound for nonnegative affine delays: see [Price of anarchy 5/2 for affine congestion games](../social-cost-le-of-is-pure-nash-of-affine.md).

## Sources

- G. Christodoulou and E. Koutsoupias, "The price of anarchy of finite congestion games", *Proceedings of the 37th Annual ACM Symposium on Theory of Computing* (STOC 2005), 67–73: Theorem 2 and its proof.
