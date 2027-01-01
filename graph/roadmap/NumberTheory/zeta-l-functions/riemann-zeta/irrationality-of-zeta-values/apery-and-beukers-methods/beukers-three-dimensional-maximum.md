# Maximum of the three-dimensional Beukers kernel

The function $f_3(x, y, z) = \frac{x(1 - x) y(1 - y) z(1 - z)}{1 - (1 - xy)z}$, defined where $1 - (1 - xy)z > 0$ on $[0, 1]^3$ and extended continuously by $0$ on the boundary locus $\{z = 1,\ xy = 0\}$, attains its global maximum on $[0, 1]^3$ uniquely at $(x, y, z) = (\sqrt{2} - 1,\ \sqrt{2} - 1,\ 1/\sqrt{2})$, with value

$$
\max_{(x, y, z) \in [0, 1]^3} f_3(x, y, z) = (\sqrt{2} - 1)^4 = 17 - 12\sqrt{2}.
$$

Writing $u = 1 - z \ge 0$ gives $1 - (1 - xy)z = u + xyz \ge xyz$, so $0 \le f_3(x, y, z) \le u = 1 - z$ on $(0, 1)^3$, establishing continuity across the singular locus $\{z = 1,\ xy = 0\}$.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, pp. 271–272.
