# Three-point inequality for the binary relative entropy

Let $d$ be the binary relative entropy and let $p, q, \varepsilon \in [0, 1]$ with $p \le q - \varepsilon \le q$
and $d(p, q) < \infty$. Then

$$
d(p, q - \varepsilon) \le d(p, q) - d(q - \varepsilon, q) \le d(p, q) - 2\varepsilon^2,
$$

where, $d(p, q)$ being a real number, the differences are taken in $[-\infty, \infty)$. With $r = q - \varepsilon$:
for $0 \le p \le r \le q \le 1$ with $d(p, q) < \infty$, moving the second argument of $d(p, \cdot)$ from $q$ down
to $r$ lowers it by at least $d(r, q) \ge 2 (q - r)^2$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy,
  <https://tor-lattimore.com/downloads/book/book.pdf>), Lemma 10.2(c) and its proof, which uses Lemma 10.2(b),
  $d(p, q) \ge 2 (p - q)^2$.
