# The Herbrand function through i_G

Let a finite group $G$ act by ring automorphisms on a discrete valuation ring $B$ with maximal ideal $\mathfrak{m}_B$, fixing the image of a commutative ring $A$, and let $x$ generate $B$ as an $A$-algebra. Let $i_G$ be the function of [The function i_G of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/the-function-i-g.md) for $x$, $\varphi$ the Herbrand function of [The Herbrand function of a finite Galois extension of local fields](../herbrand-s-function-and-the-upper-numbering/the-herbrand-function.md) at $P = \mathfrak{m}_B$, and $g_0 = |G_0|$ the order of the ramification group of index $0$ at $\mathfrak{m}_B$. Then for every real $u \ge -1$

$$\varphi(u) = \frac{1}{g_0} \sum_{s \in G} \min\{i_G(s), u + 1\} - 1,$$

where the minimum is taken in $[0, +\infty]$, so that $\min\{+\infty, u + 1\} = u + 1$.

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields are perfect of characteristic $p > 0$, with $G = \operatorname{Gal}(L/K)$ acting on $B = \mathcal{O}_L$, $A = \mathcal{O}_K$ and $x$ a generator of $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra (which exists by [Monogenicity of extensions with separable residue field extension](../monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md)), this is Fontaine–Ouyang's Proposition 1.70 for $\varphi_{L/K}$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, p. 27, Proposition 1.70 and its proof.
