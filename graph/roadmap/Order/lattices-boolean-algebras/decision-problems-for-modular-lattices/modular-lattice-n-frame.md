# An n-frame in a modular lattice

Let $n\ge 2$ be an integer and let $L$ be a modular lattice. An $n$-frame is a tuple $(a_\perp,a_1,\ldots,a_n,c_{12},\ldots,c_{1n})$ of elements of $L$ satisfying, for every $2\le j\le n$,

$$
\begin{aligned}
a_j\wedge\bigvee_{i=1}^{j-1}a_i &= a_\perp,\\
a_1\wedge c_{1j} &= a_j\wedge c_{1j}=a_\perp,\\
a_1\vee a_j &= a_1\vee c_{1j}=a_j\vee c_{1j}.
\end{aligned}
$$

The frame presentation uses a distinct generator symbol for each entry of the tuple. A model of this presentation may assign the same lattice element to different symbols; $a_\perp$ need not be the least element of $L$.

## Depends on

- [Modular lattice](../modular-lattice.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, "On the equational theory of finite modular lattices", Order 42(3), 2025, doi:10.1007/s11083-025-09707-y, arXiv:2406.04237v5, Section 3.4, pp. 9–10.
