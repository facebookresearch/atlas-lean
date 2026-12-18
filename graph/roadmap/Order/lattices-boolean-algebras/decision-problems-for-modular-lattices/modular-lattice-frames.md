# Frames in modular lattices

Let $L$ be a modular lattice and let $m\ge 2$ be an integer. An $m$-frame in $L$ is a list $(o,a_1,\ldots,a_m,c_{12},\ldots,c_{1m})$ of elements of $L$, not required to be distinct, with the following relations for every $j$ with $2\le j\le m$:

$$
\begin{aligned}
a_j\wedge\bigvee_{i=1}^{j-1}a_i &= o,\\
a_1\wedge c_{1j} &= a_j\wedge c_{1j}=o,\\
a_1\vee c_{1j} &= a_j\vee c_{1j}=a_1\vee a_j.
\end{aligned}
$$

Here $\wedge$ and $\vee$ denote meet and join in $L$.

## Depends on

- [Modular lattice](../modular-lattice.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, "On the equational theory of finite modular lattices", Order 42(3) (2025), 755–784, doi:10.1007/s11083-025-09707-y; arXiv:2406.04237v5, §3.4, relations (1)–(3), p. 10.
