# Upper bounds on the rainbow cycle number

For every integer $d \ge 1$, the [rainbow cycle number](rainbow-cycle-number.md) $R(d)$ satisfies $d \le R(d) \le d^4 + d$, and for every $\varepsilon > 0$ there is an integer $D$ such that $R(d) \le (1 + \varepsilon)\, d \log d$ (natural logarithm) for every integer $d\ge\max(1,D)$.

Moreover, let $n$, $k$ and $d$ be nonnegative integers with $k > d^4 + d$, and let $G$ be a directed graph on $n$ vertices whose vertices are split into $k$ nonempty parts of at most $d$ vertices each (arcs inside a part are allowed), in which every vertex has an incoming neighbour in each other part. Then $G$ has a [rainbow cycle](has-rainbow-cycle.md): a directed cycle of positive length whose vertices lie in pairwise distinct parts, where a loop at a vertex counts as a cycle of length one.

## Sources

- B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, P. Misra, "Improving EFX Guarantees through Rainbow Cycle Number", EC 2021, arXiv:2103.01628; Mathematics of Operations Research 49(4) (2024), 2323–2340, as "Improving envy freeness up to any good guarantees through rainbow cycle number". Numbering of arXiv:2103.01628v1: Theorem 3, for $R(d) \le d^4 + d$ and the rainbow cycle, and Lemma 22, for $R(d) \ge d$.
- H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, "EFX: A Simpler Approach and an (Almost) Optimal Guarantee via Rainbow Cycle Number", EC 2023; Operations Research 73(2) (2025), 738–751; arXiv:2205.07638 (titled "EFX Allocations: Simplifications and Improvements"). Numbering of arXiv:2205.07638v2: Theorem 11, stated there as $R(d) \le (1 + o(1))\, d \log d$.
