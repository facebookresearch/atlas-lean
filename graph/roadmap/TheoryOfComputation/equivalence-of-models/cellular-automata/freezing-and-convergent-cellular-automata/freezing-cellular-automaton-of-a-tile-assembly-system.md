# Freezing cellular automaton of a tile assembly system

A finite abstract tile assembly system can be presented as a two-dimensional cellular automaton on the tiles together with an empty state, whose local rule fills each empty cell whenever its four cardinal neighbors make at least one tile compatible.

Let $\mathcal{T} = (T, \sigma, \tau)$ be a finite [tile assembly system](abstract-tile-assembly-model.md) (so $T$ and $\mathrm{dom}\,\sigma$ are finite and $\tau \in \mathbb{N}$). Choose a fresh symbol $\epsilon \notin T$ representing an empty cell and set $Q = T \cup \{\epsilon\}$, equipped with the flat [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $\preceq$ in which $t \preceq \epsilon$ for every $t \in T$ and distinct elements of $T$ are incomparable. Let $V = \{(x, y) \in \mathbb{Z}^2 : |x| + |y| \le 1\}$ be the von Neumann neighborhood and $U = V \setminus \{(0, 0)\} = U_2$.

**Monotone local compatibility rules.** A *monotone local compatibility rule* on $(Q, \preceq)$ is a relation $R \subseteq Q^U \times Q$ such that $(m, \epsilon) \in R$ for all $m \in Q^U$, and whenever $(m, t) \in R$ and $m' \preceq m$ pointwise on $U$, also $(m', t) \in R$.

For the tile assembly system $\mathcal{T}$, its *local compatibility rule* $R_{\mathcal{T}} \subseteq Q^U \times Q$ consists of all pairs $(m, \epsilon)$ ($m \in Q^U$) together with all pairs $(m, t)$ ($m \in Q^U$, $t \in T$) such that

$$
\sum_{\vec u \in M_{\mathrm{loc}}(m, t)} \mathrm{str}_t(\vec u) \ge \tau,
$$

where $M_{\mathrm{loc}}(m, t) = \{\vec u \in U : m(\vec u) \ne \epsilon \text{ and } m(\vec u)(-\vec u) = t(\vec u)\}$.

**Associated cellular automaton and seed configuration.** Fix a linear order $\le_{\mathrm{tie}}$ on $Q$ extending $\preceq$ (so $t <_{\mathrm{tie}} \epsilon$ for every $t \in T$, breaking ties arbitrarily among tiles in $T$). For any monotone local compatibility rule $R \subseteq Q^U \times Q$, the *associated cellular automaton* $F_R : Q^{\mathbb{Z}^2} \to Q^{\mathbb{Z}^2}$ is the two-dimensional [cellular automaton](../cellular-automata-on-z-d.md) with finite state set $Q$, neighborhood $V$, and local transition function given for $c \in Q^{\mathbb{Z}^2}$ and $z \in \mathbb{Z}^2$ by

$$
F_R(c)_z = \begin{cases}
c_z & \text{if } c_z \ne \epsilon, \\
\min_{\le_{\mathrm{tie}}} \{t \in Q : (c|_{z+U}, t) \in R\} & \text{if } c_z = \epsilon,
\end{cases}
$$

where $c|_{z+U} \in Q^U$ is the restriction $\vec u \mapsto c_{z+\vec u}$. The minimum is taken over a nonempty finite set because $(c|_{z+U}, \epsilon) \in R$, and equals $\epsilon$ if and only if no tile $t \in T$ satisfies $(c|_{z+U}, t) \in R$.

Any $T$-configuration $\alpha : \mathbb{Z}^2 \rightharpoonup T$ is identified with the configuration $\bar\alpha \in Q^{\mathbb{Z}^2}$ given by $\bar\alpha(z) = \alpha(z)$ for $z \in \mathrm{dom}\,\alpha$ and $\bar\alpha(z) = \epsilon$ for $z \notin \mathrm{dom}\,\alpha$. In particular, the *seed configuration* of $\mathcal{T}$ is $c_0 = \bar\sigma \in Q^{\mathbb{Z}^2}$ (when $\sigma$ places a single seed tile $s \in T$ at $(0, 0)$, $c_0(0, 0) = s$ and $c_0(z) = \epsilon$ for all $z \ne (0, 0)$).

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)
- [Cellular automata on ℤ^d](../cellular-automata-on-z-d.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, "Freezing, Bounded-Change and Convergent Cellular Automata", *Discrete Mathematics & Theoretical Computer Science* 24(1) (2022), paper 2 (5734), doi:[10.46298/dmtcs.5734](https://doi.org/10.46298/dmtcs.5734) (same numbering and pagination as [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4)): Section 1 (von Neumann neighborhood, p. 3) and Example 5, Section 2 (pp. 5-6). The source keeps the local compatibility rule abstract (footnote (iii), p. 5), writes the minimum in $F_R$ for the partial order $\preceq$ without specifying how incomparable tiles are chosen, and defines $c_0$ only for a single seed tile at the origin (Example 5, p. 6); the linear tie-breaking order $\le_{\mathrm{tie}}$ and the general finite seed $c_0 = \bar\sigma$ are this page's conventions.
- James I. Lathrop, Jack H. Lutz and Scott M. Summers, "Strict Self-Assembly of Discrete Sierpinski Triangles", *Theoretical Computer Science* 410(4-5) (2009), 384-405, doi:[10.1016/j.tcs.2008.09.062](https://doi.org/10.1016/j.tcs.2008.09.062); read in [arXiv:0903.1818v1](https://arxiv.org/abs/0903.1818v1): Section 2.2, Definition 6 (p. 4), for the concrete strength rule $R_{\mathcal{T}}$ requiring the sum of matching glue strengths to be at least $\tau$.
