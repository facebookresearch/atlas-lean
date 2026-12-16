# The Herbrand function of a finite Galois extension of local fields

Let a group $G$ act on a commutative ring $B$ by ring automorphisms, let $P$ be an ideal of $B$, and for a real number $t$ let $G_t = G_{\lceil t \rceil}$ be the ramification group of [Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md) at $P$, for the smallest integer $\lceil t \rceil \ge t$. The **Herbrand function** is

$$\varphi(u) = \int_0^u \frac{dt}{(G_0 : G_t)} \qquad (u \in \mathbb{R}),$$

where $(G_0 : G_t)$ is the index of $G_t \cap G_0$ in $G_0$ (`Subgroup.relIndex`), which is $1$ for $t \le 0$. When that index is infinite, `Subgroup.relIndex` is $0$, and so is the integrand, whose inverse is taken with $0^{-1} = 0$.

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields are perfect of characteristic $p > 0$, with $G = \operatorname{Gal}(L/K)$ acting on $B = \mathcal{O}_L$ and $P = \mathfrak{m}_L$, this is Fontaine–Ouyang's $\Phi = \varphi_{L/K}$ (1.39) on $[-1, +\infty)$: they read $(G_0 : G_t)$ as $(G_{-1} : G_0)^{-1}$ at the single point $t = -1$, which does not change the integral. So $\varphi(u) = u$ for $u \le 0$ (`Ideal.herbrandFunction_of_le_zero`). For finite $G$, with $g_i = |G_i|$:

- for an integer $m \ge 0$ and $m \le u \le m + 1$, $\varphi(u) = \frac{1}{g_0}\bigl(g_1 + \cdots + g_m + (u - m) g_{m+1}\bigr)$ ((1.40), `Ideal.herbrandFunction_eq`);
- $\varphi(m) + 1 = \frac{1}{g_0} \sum_{i=0}^{m} g_i$ ((1.41), `Ideal.herbrandFunction_natCast_add_one`).

For $B$ a discrete valuation ring, $P = \mathfrak{m}_B$, and $x$ a generator of $B$ over a commutative ring $A$ whose image $G$ fixes, $s \in G_u$ if and only if $i_G(s) \ge u + 1$, with $i_G$ as on [The function i_G of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/the-function-i-g.md) (`IsDiscreteValuationRing.mem_ramificationGroup_ceil_iff`).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, p. 26, the groups $G_u$, the function $\Phi = \varphi_{L/K}$ (1.39) with the convention for
  $-1 \le u \le 0$, and the formulas (1.40) and (1.41).
