# Maximum of the two-dimensional Beukers kernel

The function $f_2(x, y) = \frac{x(1 - x) y(1 - y)}{1 - xy}$, defined on $[0, 1]^2 \setminus \{(1, 1)\}$ and extended continuously by $f_2(1, 1) = 0$, attains its global maximum on $[0, 1]^2$ uniquely at $(x, y) = (\varphi^{-1}, \varphi^{-1})$, where $\varphi = (1 + \sqrt{5})/2$, with maximum value

$$
\max_{(x, y) \in [0, 1]^2} f_2(x, y) = \left(\frac{\sqrt{5} - 1}{2}\right)^5 = \varphi^{-5} = \frac{5\sqrt{5} - 11}{2}.
$$

Near the boundary corner $(1, 1)$, writing $a = 1 - x \ge 0$ and $b = 1 - y \ge 0$ gives $1 - xy = a + b - ab \ge \max(a, b)$, hence $0 \le f_2(x, y) \le \min(a, b) \to 0$ as $(x, y) \to (1, 1)$.

## Depends on

None.

## Proof depends on

None.

## Proof route

Because $f_2$ is continuous on $[0, 1]^2$, strictly positive on $(0, 1)^2$, and zero on $\partial([0, 1]^2)$, every global maximizer lies in $(0, 1)^2$ and satisfies the first-order conditions $\partial_x \log f_2 = \partial_y \log f_2 = 0$. Computing $\frac{1}{x} - \frac{1}{1-x} + \frac{y}{1-xy} = 0$ simplifies to $1 - 2x + x^2 y = 0$, and symmetrically $1 - 2y + x y^2 = 0$. Subtracting yields $(x - y)(xy - 2) = 0$; since $xy < 1 < 2$, we have $x = y$, so $x^3 - 2x + 1 = (x - 1)(x^2 + x - 1) = 0$. The unique root in $(0, 1)$ is $x = y = (\sqrt{5} - 1)/2 = \varphi^{-1}$, giving $f_2(\varphi^{-1}, \varphi^{-1}) = \varphi^{-2} (1 - \varphi^{-1})^2 / (1 - \varphi^{-2}) = \varphi^{-5}$.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269.
