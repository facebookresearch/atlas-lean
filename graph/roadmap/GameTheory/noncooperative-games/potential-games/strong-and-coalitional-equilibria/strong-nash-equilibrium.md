# Strong Nash equilibrium

Let each player $i$ in a set $I$ have a strategy set $S_i$ and a cost function $c_i : \prod_{j\in I} S_j \to \mathbb{R}$. A pure profile $s \in \prod_{j\in I} S_j$ is a *strong Nash equilibrium* if no nonempty coalition $C \subseteq I$ can switch to a profile $t$ satisfying all three conditions:

- $t_j = s_j$ for every player $j$ outside $C$;
- $c_i(t) \le c_i(s)$ for every $i \in C$;
- $c_i(t) < c_i(s)$ for at least one $i \in C$.

The coalition may be infinite. If there are no players, the condition holds vacuously.

## Sources

- Tim Roughgarden, [*Best-Case and Strong Nash Equilibria*](https://theory.stanford.edu/~tim/f13/l/l15.pdf), Stanford University, CS364A: Algorithmic Game Theory, Lecture 15 (11 November 2013), Definition 3.1, p. 7 (not read; unverified).
