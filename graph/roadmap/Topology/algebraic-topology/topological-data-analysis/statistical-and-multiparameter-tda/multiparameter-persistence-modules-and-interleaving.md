# Multiparameter persistence modules and interleaving distance

An $n$-parameter persistence module is a functor from the product poset $(\mathbb{R}^n, \le)$ to vector spaces over a field $k$, and the interleaving distance measures the smallest uniform diagonal shift $\vec{\varepsilon} = (\varepsilon, \dots, \varepsilon)$ interleaving two modules.

Let $n \ge 1$ be an integer, let $(\mathbb{R}^n, \le)$ carry the coordinatewise partial order ($u \le v$ iff $u_i \le v_i$ for all $1 \le i \le n$), and let $k$ be a field. An *$n$-parameter persistence module* is a functor $M \colon (\mathbb{R}^n, \le) \to \mathrm{Vect}_k$ assigning a $k$-vector space $M_u$ to each $u \in \mathbb{R}^n$ and linear structure maps $\varphi_M(u, v) \colon M_u \to M_v$ for $u \le v$ satisfying functoriality. For $\varepsilon \ge 0$, write $\vec{\varepsilon} = (\varepsilon, \dots, \varepsilon) \in \mathbb{R}^n$ and define the shifted module $M(\vec{\varepsilon})_u = M_{u + \vec{\varepsilon}}$.

An *$\varepsilon$-interleaving* between $M$ and $N$ consists of natural transformations $f \colon M \to N(\vec{\varepsilon})$ and $g \colon N \to M(\vec{\varepsilon})$ such that for every $u \in \mathbb{R}^n$,

$$g_{u + \vec{\varepsilon}} \circ f_u = \varphi_M(u, u + 2\vec{\varepsilon}), \qquad f_{u + \vec{\varepsilon}} \circ g_u = \varphi_N(u, u + 2\vec{\varepsilon}).$$

The *multiparameter interleaving distance* is $d_I(M, N) = \inf\{\varepsilon \ge 0 : M \text{ and } N \text{ are } \varepsilon\text{-interleaved}\} \in [0, +\infty]$. It is an extended pseudometric generalizing [$\delta$-interleaving](../persistence-modules-and-barcodes/interleaving.md) ($n = 1$), and over a prime field it is universal among all stable extended pseudometrics on $n$-parameter persistence modules (Lesnick 2015, Theorem 5.5).

## Depends on

- [$\delta$-interleaving](../persistence-modules-and-barcodes/interleaving.md)
- [Isometry theorem for interleaving and bottleneck distances](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)

## Proof depends on

- [Triangle inequality for interleavings](../persistence-modules-and-barcodes/interleaving-trans.md)

## Sources

- M. Lesnick, [The theory of the interleaving distance on multidimensional persistence modules](https://doi.org/10.1007/s10208-015-9255-y), *Foundations of Computational Mathematics* 15 (2015), 613–650, §2 and Theorems 3.4 and 5.5.
- G. Carlsson and A. Zomorodian, [The theory of multidimensional persistence](https://doi.org/10.1007/s00454-009-9176-0), *Discrete & Computational Geometry* 42 (2009), 71–93, §2.
