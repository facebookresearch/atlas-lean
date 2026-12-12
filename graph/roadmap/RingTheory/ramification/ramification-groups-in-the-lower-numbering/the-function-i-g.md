# The function i_G of a finite Galois extension of local fields

Let $B$ be a discrete valuation ring with normalized additive valuation $v_B$, let a group $G$ act on $B$ by ring automorphisms, and let $x \in B$. Put

$$i_G \colon G \to \mathbb{N} \cup \{+\infty\}, \qquad i_G(s) = v_B(s(x) - x).$$

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields are perfect of characteristic $p > 0$, with $G = \operatorname{Gal}(L/K)$ acting on $B = \mathcal{O}_L$ and $x$ a generator of $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra, this is Fontaine–Ouyang's function $i_G$ (1.37); such an $x$ exists by [Monogenicity of extensions with separable residue field extension](../monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md), the residue extension being separable as $k_K$ is perfect. For a group $G$ acting on $B$ fixing the image of a commutative ring $A$, and $x$ generating $B$ as an $A$-algebra:

- $i_G(s) = \inf_{b \in B} v_B(s(b) - b)$ (`IsDiscreteValuationRing.iG_eq_iInf`), so that $i_G$ does not depend on the generator $x$ (`IsDiscreteValuationRing.iG_eq_iG`);
- $i_G(1) = +\infty$ (`IsDiscreteValuationRing.iG_one`, for any $x$);
- $i_G(s) \ge i + 1$ if and only if $s \in G_i$, for every integer $i \ge -1$, with $G_i$ as on [Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md) at the maximal ideal (`IsDiscreteValuationRing.le_iG_iff_mem_ramificationGroup`, which is [Ramification groups through a generator of the ring of integers](../ramification-groups-in-the-lower-numbering/ramification-groups-through-a-generator.md) with $i_G$ unfolded);
- $i_G(tst^{-1}) = i_G(s)$ (`IsDiscreteValuationRing.iG_conj`);
- $i_G(st) \ge \min\{i_G(s), i_G(t)\}$ (`IsDiscreteValuationRing.min_iG_le_iG_mul`, for any $x$).

These are Fontaine–Ouyang's properties (i)–(iv) of $i_G$, and its independence of $x$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 22 (the generator $x$, "such an $x$ exists by $p$-adic analysis"); §1.3.3, p. 25, the function $i_G$
  (1.37) and its properties (i)–(iv).
