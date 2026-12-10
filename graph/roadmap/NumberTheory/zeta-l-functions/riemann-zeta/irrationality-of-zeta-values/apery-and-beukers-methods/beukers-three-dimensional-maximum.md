# Maximum of the three-dimensional Beukers kernel

The function $f_3(x, y, z) = \frac{x(1 - x) y(1 - y) z(1 - z)}{1 - (1 - xy)z}$, defined where $1 - (1 - xy)z > 0$ on $[0, 1]^3$ and extended continuously by $0$ on the boundary locus $\{z = 1,\ xy = 0\}$, attains its global maximum on $[0, 1]^3$ uniquely at $(x, y, z) = (\sqrt{2} - 1,\ \sqrt{2} - 1,\ 1/\sqrt{2})$, with value

$$
\max_{(x, y, z) \in [0, 1]^3} f_3(x, y, z) = (\sqrt{2} - 1)^4 = 17 - 12\sqrt{2}.
$$

Writing $u = 1 - z \ge 0$ gives $1 - (1 - xy)z = u + xyz \ge xyz$, so $0 \le f_3(x, y, z) \le u = 1 - z$ on $(0, 1)^3$, establishing continuity across the singular locus $\{z = 1,\ xy = 0\}$.

## Depends on

None.

## Proof depends on

None.

## Proof route

For fixed $x, y \in (0, 1)$, let $w = 1 - xy \in (0, 1)$. Maximizing $z(1 - z) / (1 - wz)$ over $z \in (0, 1)$ by differentiating its logarithm gives the unique critical point $z = (1 - \sqrt{1 - w})/w = (1 + \sqrt{xy})^{-1}$, at which $z(1 - z) / (1 - wz) = (1 + \sqrt{xy})^{-2}$. Thus $\max_{z \in [0, 1]} f_3(x, y, z) = \frac{x(1-x)y(1-y)}{(1 + \sqrt{xy})^2}$. By the AM–GM inequality $(1 - x)(1 - y) \le (1 - \sqrt{xy})^2$ with equality iff $x = y$, so setting $t = \sqrt{xy} \in (0, 1)$ gives $f_3(x, y, z) \le \bigl(\frac{t(1 - t)}{1 + t}\bigr)^2$. Differentiating $g(t) = t(1 - t)/(1 + t)$ gives $g'(t) = (1 - 2t - t^2)/(1 + t)^2$, whose unique root in $(0, 1)$ is $t = \sqrt{2} - 1$, where $g(\sqrt{2} - 1) = (\sqrt{2} - 1)^2$ and $z = (1 + t)^{-1} = 1/\sqrt{2}$.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, pp. 271–272.
