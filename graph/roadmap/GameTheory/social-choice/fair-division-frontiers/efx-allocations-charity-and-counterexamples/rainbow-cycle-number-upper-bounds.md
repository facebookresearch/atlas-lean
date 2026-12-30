# Upper bounds on the rainbow cycle number

Let $d$ and $k$ be nonnegative integers. Consider a finite digraph whose vertices are partitioned into $k$ nonempty parts of at most $d$ vertices each. Suppose every vertex has an incoming neighbour in each other part. A *rainbow cycle* is a directed cycle of positive length whose vertices lie in pairwise distinct parts. A loop counts as a rainbow cycle of length one, and two opposite arcs between different parts count as one of length two.

For $d \ge 1$, [the rainbow cycle number $R(d)$](rainbow-cycle-number.md) is the largest $k$ for which such a digraph exists with arcs only between different parts and with no rainbow cycle. It satisfies

$$
d \le R(d) \le d^4 + d.
$$

If $k > d^4 + d$, every digraph satisfying the size and incoming neighbour conditions above contains a rainbow cycle, even if arcs within a part are allowed. These hypotheses exclude $d = 0$ and graphs with no vertices.

Moreover, for every real $\varepsilon > 0$ there is a nonnegative integer $D$ such that every positive integer $d \ge D$ satisfies

$$
R(d) \le (1 + \varepsilon)\, d \log d,
$$

where $\log$ is the natural logarithm.

## Remarks

The source's claims beyond the statement above. Quoted from Chaudhury, Garg, Mehlhorn, Mehta and Misra, arXiv:2103.01628v1, CC BY 4.0, Theorem 3 (restated as Theorem 21 in Section 5), on such a digraph with $k > d^4 + d$ parts: "there exists a cycle in G visiting each part at most once, and it can be found in time polynomial in k."

## Sources

- B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, P. Misra, "Improving EFX Guarantees through Rainbow Cycle Number", EC 2021, arXiv:2103.01628.
- H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, "EFX: A Simpler Approach and an (Almost) Optimal Guarantee via Rainbow Cycle Number", EC 2023; Operations Research (2024); arXiv:2205.07638 (titled "EFX Allocations: Simplifications and Improvements").
