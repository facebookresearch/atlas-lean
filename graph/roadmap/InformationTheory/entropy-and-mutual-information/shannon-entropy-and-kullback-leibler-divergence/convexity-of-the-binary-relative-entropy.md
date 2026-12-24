# Convexity of the binary relative entropy

Let $d$ be the binary relative entropy. For every $q \in [0, 1]$ the function $p \mapsto d(p, q)$, and for every
$p \in [0, 1]$ the function $q \mapsto d(p, q)$, is convex on $[0, 1]$ as a function with values in
$(-\infty, \infty]$: for $a, b, \lambda \in [0, 1]$,

$$
d\big(\lambda a + (1 - \lambda) b, q\big) \le \lambda\, d(a, q) + (1 - \lambda)\, d(b, q), \qquad
d\big(p, \lambda a + (1 - \lambda) b\big) \le \lambda\, d(p, a) + (1 - \lambda)\, d(p, b),
$$

in $(-\infty, \infty]$, with $0 \cdot \infty = 0$. Moreover $d(p, q) \ge 0$, with equality if and only if $p = q$. So $d(\cdot, q)$ has the
unique minimiser $q$ and $d(p, \cdot)$ the unique minimiser $p$.

## Expansion

Statement prerequisites:

- [Binary Relative Entropy](binary-relative-entropy-2.md)

Proof prerequisites:

- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy,
  <https://tor-lattimore.com/downloads/book/book.pdf>), Lemma 10.2(a) and its proof.
