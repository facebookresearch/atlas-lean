# Directed hooked squares

A directed hooked square is a square block of grid points labeled $a$ that has a dent and a hook of a prescribed height on each of its four sides, with its start point at the middle of one side and its end point just outside the middle of a side, possibly the same one.

Write $N$, $E$, $S$ and $W$ for the north, east, south and west sides. Let $h$, $h_N$, $h_E$, $h_S$ and $h_W$ be positive integers with $h_N, h_E, h_S, h_W \le h$, and let $b, e \in \{N, E, S, W\}$ ($b = e$ is allowed). The *directed hooked square* $\mathrm{DHS}_h(h_N, h_E, h_S, h_W)^b_e$ is the [directed figure](directed-figures-and-decipherable-directed-figur.md) over the one-letter alphabet $\{a\}$ that labels every point of its domain with $a$ and has

- the domain

    $$
    \bigl(B \setminus (H_N^- \cup H_E^- \cup H_S^- \cup H_W^-)\bigr) \cup H_N^+ \cup H_E^+ \cup H_S^+ \cup H_W^+,
    $$

    where $B = \{-h - 2, \dots, h + 2\}^2$ and the sets $H^-$ (the dents) and $H^+$ (the hooks) are given below;
- the start point $(0, h + 2)$, $(h + 2, 0)$, $(0, -h - 2)$ or $(-h - 2, 0)$ when $b$ is $N$, $E$, $S$ or $W$ respectively;
- the end point $(0, h + 3)$, $(h + 3, 0)$, $(0, -h - 3)$ or $(-h - 3, 0)$ when $e$ is $N$, $E$, $S$ or $W$ respectively.

All coordinates are integers. The dents are

$$
\begin{aligned}
H_N^- &= \{(-1, y) : h + 2 - h_N \le y \le h + 2\} \cup \{(0, h + 2 - h_N)\}, \\
H_E^- &= \{(x, 1) : h + 2 - h_E \le x \le h + 2\} \cup \{(h + 2 - h_E, 0)\}, \\
H_S^- &= \{(1, y) : -h - 2 \le y \le -h - 2 + h_S\} \cup \{(0, -h - 2 + h_S)\}, \\
H_W^- &= \{(x, -1) : -h - 2 \le x \le -h - 2 + h_W\} \cup \{(-h - 2 + h_W, 0)\},
\end{aligned}
$$

and the hooks are

$$
\begin{aligned}
H_N^+ &= \{(1, y) : h + 3 \le y \le h + 3 + h_N\} \cup \{(0, h + 3 + h_N)\}, \\
H_E^+ &= \{(x, -1) : h + 3 \le x \le h + 3 + h_E\} \cup \{(h + 3 + h_E, 0)\}, \\
H_S^+ &= \{(-1, y) : -h - 3 - h_S \le y \le -h - 3\} \cup \{(0, -h - 3 - h_S)\}, \\
H_W^+ &= \{(x, 1) : -h - 3 - h_W \le x \le -h - 3\} \cup \{(-h - 3 - h_W, 0)\}.
\end{aligned}
$$

So $h_N$, $h_E$, $h_S$ and $h_W$ are the heights of the hooks and dents on the four sides, the figure starts on the side $b$ and ends on the side $e$, and, as for every directed figure, it is considered up to translation.

## Depends on

- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Proof depends on

None.

## Sources

- W. Moczurad, "Decidability of multiset, set and numerically decipherable directed figure codes", *Discrete Mathematics and Theoretical Computer Science* 19(1), paper 11, 2017, doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: the definition of directed hooked squares in the proof of Theorem 4 (Section 4.2, pp. 17–18), with the example of Fig. 7 (p. 18).
