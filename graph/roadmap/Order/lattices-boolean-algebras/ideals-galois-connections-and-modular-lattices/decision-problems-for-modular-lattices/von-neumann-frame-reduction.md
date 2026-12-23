# Reduction of a von Neumann frame

Let $n\ge 2$ be an integer and let $\Phi=(a_\bot,a_1,\ldots,a_n,c_{12},\ldots,c_{1n})$ be a von Neumann $n$-frame in a modular lattice $L$. Given $b,d\in L$ with $a_\bot\le b\le d\le a_1$, put

$$
q(t)=t\vee\bigvee_{j=2}^{n}\bigl(a_j\wedge(t\vee c_{1j})\bigr)\qquad(t\in L).
$$

The reduction of $\Phi$ by $b,d$ is the tuple obtained by replacing $a_\bot$ by $q(b)$ and replacing each of the other entries $x$ by $(x\wedge q(d))\vee q(b)$, in the original order.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-frame.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, "On the equational theory of finite modular lattices", Order 42 (2025), 755–784, https://doi.org/10.1007/s11083-025-09707-y; arXiv:2406.04237v5, §3.5, pp. 10–11.
