# Membership in $T_{a,b}$ by one equation in seven variables

Let $a, b, t \in \mathbb{Q}$. Then $t \in T_{a,b}$, [Poonen's set](integrality-sets.md), if and only if there are
$x_1, x_2, x_3, x_4, y_2, y_3, y_4 \in \mathbb{Q}$ with

$$\left(x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2 - 1\right)^2 + \prod_{n=0}^{2309}
\left((n - t - 2x_1)^2 - 4a y_2^2 - 4b y_3^2 + 4ab y_4^2 - 4\right)^2 = 0.$$

A sum of two rational squares vanishes exactly when both do, and a product exactly when a factor does; the
$n$-th factor vanishes exactly when $y = (n - t - 2x_1)/2 + y_2 i + y_3 j + y_4 ij$ has reduced norm $1$. With
$S_{a,b} = -S_{a,b}$, $t = (-2x_1) + (2x_1 + t - n) + n$ is then an element of $T_{a,b}$, and conversely. The
source takes $a, b \in \mathbb{Q}^\times$; the statement holds for all $a, b$. The factor is as printed in the
source, $(n - t - 2x_1)^2$; it corresponds to $2y_1 = n - t - 2x_1$, which defines the same set as
$2y_1 = t - n - 2x_1$ because $S_{a,b} = -S_{a,b}$.

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: proof of
  Theorem 4.1, p. 4.
