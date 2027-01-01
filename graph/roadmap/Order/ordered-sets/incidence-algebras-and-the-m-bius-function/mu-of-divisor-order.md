# Möbius function of the divisor order

Order the positive integers by divisibility: $a \preceq b$ means $a \mid b$.
Equivalently, represent each integer by its multiset of prime factors and order these
multisets by inclusion, counting multiplicity.

Let $\mu_{\preceq}$ be the integer-valued Möbius function of this order and let
$\mu$ be the classical arithmetic Möbius function. For all positive integers $a$ and $b$,

$$
\mu_{\preceq}(a,b) =
\begin{cases}
\mu(b/a) & \text{if } a \mid b, \\
0 & \text{if } a \nmid b.
\end{cases}
$$

In particular, when $a=b$ the quotient is $1$ and the value is $1$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, Chapter 3.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368.
