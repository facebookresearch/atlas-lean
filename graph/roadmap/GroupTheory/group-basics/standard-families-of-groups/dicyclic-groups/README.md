# Dicyclic groups

For a nonnegative integer $n$, the dicyclic family $Q(n)$ has elements of two distinct forms, $a_i$ and $xa_i$. The index $i$ ranges over integers modulo $2n$, or over all integers if $n=0$. The identity is $a_0$, and the four products are

$$
\begin{aligned}
a_i a_j &= a_{i+j},             & a_i(xa_j) &= xa_{j-i},\\
(xa_i)a_j &= xa_{i+j},          & (xa_i)(xa_j) &= a_{n+j-i}.
\end{aligned}
$$

## Idea

The product of two elements from the second family lands in the first. Its index involves an extra shift by $n$, in addition to the difference of the two indices.

## Statements

- [The two families of dicyclic elements](the-two-families-of-dicyclic-elements.md) — `QuaternionGroup`.
- [The common square in the second dicyclic coset](the-common-square-in-the-second-dicyclic-coset.md)
