# Three-point inequality for the binary relative entropy

Let $d$ be the binary relative entropy and let $p, q, \varepsilon \in [0, 1]$ with $p \le q - \varepsilon \le q$
and $d(p, q) < \infty$. Then

$$
d(p, q - \varepsilon) \le d(p, q) - d(q - \varepsilon, q) \le d(p, q) - 2\varepsilon^2,
$$

where, $d(p, q)$ being a real number, the differences are taken in $[-\infty, \infty)$. With $r = q - \varepsilon$:
for $0 \le p \le r \le q \le 1$ with $d(p, q) < \infty$, moving the second argument of $d(p, \cdot)$ from $q$ down
to $r$ lowers it by at least $d(r, q) \ge 2 (q - r)^2$.

## Expansion

The following is derived here, not stated in the source. As $d$ takes its values in $(-\infty, \infty]$, the first
inequality forces $d(q - \varepsilon, q) < \infty$, since otherwise its right side would be $-\infty$; then
$d(p, q - \varepsilon)$, at most the real number $d(p, q) - d(q - \varepsilon, q)$, is a real number too. So all the
values involved are real numbers, and the two inequalities read
$d(p, q - \varepsilon) + d(q - \varepsilon, q) \le d(p, q)$ and
$d(p, q - \varepsilon) + 2\varepsilon^2 \le d(p, q)$. Written with these sums in $(-\infty, \infty]$, they also hold
when $d(p, q) = \infty$, where they are immediate.

## Proof

If $0 < q - \varepsilon$ and $q < 1$, then $d(x, q - \varepsilon)$ and $d(x, q)$ are real numbers for every
$x \in [0, 1]$, and the real function

$$
x \mapsto d(x, q - \varepsilon) - d(x, q) = x \log \frac{q}{q - \varepsilon} + (1 - x) \log \frac{1 - q}{1 - q + \varepsilon}
$$

is affine and nondecreasing on $[0, 1]$, so its value at $p$ is at most its value at $q - \varepsilon$, which is
$-d(q - \varepsilon, q)$; this is the first inequality. If $q - \varepsilon = 0$, then $p = 0$, $d(0, q) = d(p, q)$
is a real number, $d(p, q - \varepsilon) = d(0, 0) = 0$ and
$d(p, q) - d(q - \varepsilon, q) = d(0, q) - d(0, q) = 0$. If $q = 1$ and $\varepsilon > 0$, then $p < 1$ and
$d(p, 1) = \infty$, which the hypothesis excludes. If $\varepsilon = 0$, then $d(q, q) = 0$ and both inequalities
are equalities. The second inequality follows from $d(q - \varepsilon, q) \ge 2\varepsilon^2$, the binary Pinsker
inequality when $0 < q < 1$, and immediate from the definition otherwise.

## Depends on

- [Binary relative entropy](binary-relative-entropy.md)

## Proof depends on

- [Binary Pinsker inequality on the closed interval](../../information-inequalities/binary-pinsker-of-mem-icc.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy,
  <https://tor-lattimore.com/downloads/book/book.pdf>), Lemma 10.2(c) and its proof, which uses Lemma 10.2(b),
  $d(p, q) \ge 2 (p - q)^2$.
