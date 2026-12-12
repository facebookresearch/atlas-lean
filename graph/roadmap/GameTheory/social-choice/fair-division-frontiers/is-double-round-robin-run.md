# Run of the double round-robin algorithm

Let `order` list $n \ge 1$ agents, and let the
agents value the items additively, with values $v_i(o)$ of either sign. A run is a pair of drafts.

* The first phase allocates the items that no agent values positively ($v_i(o) \le 0$ for every
  agent $i$), together with $k$ dummy items worth $0$ to every agent, in $a n$ turns: `chores t` is
  the item taken at turn $t$, by the agent at position $t \bmod n$ of `order`, and that agent values
  it at least as much as every item taken later in the phase.
* The second phase allocates the items that some agent values positively, in the reverse order:
  `goods t` is the item taken at turn $t$, by the agent at position $n - 1 - (t \bmod n)$ of
  `order`, who values it at least as much as every item taken later, dummy items worth $0$
  included, and, if it is not a dummy item, values it positively. If no remaining item is worth
  more than $0$ to that agent, the agent takes one of the $D$ dummy items, that is, passes.

Ties may be broken in any way.

## Sources

- introduced here, for the double round-robin algorithm of H. Aziz, I. Caragiannis, A. Igarashi and T. Walsh, *Fair allocation of indivisible goods and chores*, Autonomous Agents and Multi-Agent Systems 36 (2022), article 3; Proceedings of the 28th International Joint Conference on Artificial Intelligence (IJCAI 2019), 53–59 (numbering of arXiv:1807.10684v4, the version read: Algorithm 1, p. 8), which is stated there with fewer than $n$ dummy items in the first phase and stops once every item is allocated.
