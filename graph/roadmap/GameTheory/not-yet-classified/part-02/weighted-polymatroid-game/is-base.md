# Base strategies in the coordinate game

For a finite ground set $E$, a real set function $f$ on its subsets and a vector $x\in\mathbb R^E$,
the base constraints require $x_i\ge 0$, $x(T)\le f(T)$ for every $T\subseteq E$, and
$x(E)=f(E)$, where $x(T)=\sum_{i\in T}x_i$. These constraints define a predicate even for an
empty ground set or arbitrary $f$. In the game the maximizer chooses such a vector directly.

## Sources

- Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988; open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3), 17 October 2021, §2.1, pp. 4–5, and §2.2, pp. 5–6. The paper uses a nonempty ground set and a normalized, nondecreasing submodular rank; the predicate alone does not require these.
