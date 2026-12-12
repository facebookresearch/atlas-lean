# Kolmogorov–Levin chain rule for encoded pairs

Let $C(x)$ be plain Kolmogorov complexity, the shortest program length for printing $x$ on a fixed optimal machine. Let $C(y\mid x)$ be the shortest program length for printing $y$ with $x$ as auxiliary input. Write $C(x,y)$ for the plain complexity of a fixed computable injective encoding of the ordered pair $(x,y)$.

For all binary strings $x,y$ of lengths at most $n$, with $n\ge2$,

$$
C(x,y)=C(x)+C(y\mid x)+O(\log n).
$$

The error is uniform in the two strings. The pair encoding distinguishes different splits into components.

## Proof idea

For the upper bound, concatenate descriptions of the first string and of the second given the first, with enough information to separate them. For the reverse bound, enumerate pairs of complexity at most $C(x,y)$ and group them by their first component. A large group gives a short description of its first component, while an index within that group describes the second component given the first.

## Depends on

- [Kolmogorov complexity](../../../kolmogorov-complexity/k.md)

## Proof depends on

None.

## Sources

- Alexander Shen, Vladimir A. Uspensky and Nikolay Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*, AMS, 2017, §§2.1–2.2, Theorem 21 (p. 37).
