# Mixing inequality for vectors

Let $V$ be a nonempty finite set, $d \in \mathbb{R}$, $c > 0$
and $A$ a real matrix indexed by $V \times V$ whose rows all sum to $d$, such that
$\lVert A x \rVert \le c \lVert x \rVert$ (Euclidean norms) for every $x : V \to \mathbb{R}$ with
$\sum_{i \in V} x_i = 0$. Then for all $x, y : V \to \mathbb{R}$,

$$x \cdot A y \le \frac{d}{|V|} \Bigl(\sum_{i \in V} x_i\Bigr) \Bigl(\sum_{i \in V} y_i\Bigr)
+ \frac{c}{2} (x \cdot x + y \cdot y).$$
