# Frames in modular lattices

Let $n\ge 2$ be an integer and let $L$ be a modular lattice with meet $\wedge$ and join $\vee$. An $n$-frame in $L$ consists of elements $a_\bot,a_1,\ldots,a_n,c_{12},\ldots,c_{1n}$ such that, for each $2\le j\le n$,

$$
\begin{aligned}
a_j\wedge\bigvee_{i=1}^{j-1}a_i&=a_\bot,\\
a_1\wedge c_{1j}&=a_j\wedge c_{1j}=a_\bot,\\
a_1\vee a_j&=a_1\vee c_{1j}=a_j\vee c_{1j}.
\end{aligned}
$$

The frame top is $a_\top=\bigvee_{i=1}^n a_i$. The frame bottom $a_\bot$ and top $a_\top$ need not be bounds of $L$. As a presentation these equations use distinct generator symbols; their values in a model need not be distinct.

## Depends on

- [Modular lattice](../modular-lattice.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, "On the equational theory of finite modular lattices", Order 42 (2025), 755–784, doi:10.1007/s11083-025-09707-y, arXiv:2406.04237v5, Section 3.4, equations (1)–(3), p. 10.
