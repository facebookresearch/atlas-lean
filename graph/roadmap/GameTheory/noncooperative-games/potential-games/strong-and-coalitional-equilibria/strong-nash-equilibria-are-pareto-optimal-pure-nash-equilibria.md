# Strong Nash equilibria are Pareto optimal pure Nash equilibria

Consider a cost-minimization game with a set $I$ of players, which may be empty or infinite, in which each player $i$ has a set $S_i$ of strategies and a real-valued cost $c_i(s)$ for every profile $s = (s_i)_{i \in I}$. Let $s$ be a [strong Nash equilibrium](strong-equilibrium-strong-nash-equilibrium-and-k-resilience.md): no nonempty coalition $C \subseteq I$, finite or infinite, can switch to a profile $t$ that agrees with $s$ outside $C$ with $c_i(t) \le c_i(s)$ for every $i \in C$ and $c_i(t) < c_i(s)$ for some $i \in C$. Then $s$ is a [pure Nash equilibrium](../is-pure-nash.md): $c_i(s) \le c_i(s')$ for every player $i$ and every profile $s'$ that differs from $s$ at most in the strategy of $i$. And $s$ is Pareto optimal: no profile $s'$ satisfies $c_i(s') \le c_i(s)$ for all players $i$ with strict inequality for some player.

## Sources

- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture #15: Best-Case and Strong Nash Equilibria", Stanford University, 11 November 2013, §3, Definition 3.1 and the remarks after it: every strong Nash equilibrium is a Nash equilibrium, since singleton coalitions may deviate, and the coalition of all players may deviate too. That this makes every strong Nash equilibrium Pareto optimal is derived here. https://theory.stanford.edu/~tim/f13/l/l15.pdf
