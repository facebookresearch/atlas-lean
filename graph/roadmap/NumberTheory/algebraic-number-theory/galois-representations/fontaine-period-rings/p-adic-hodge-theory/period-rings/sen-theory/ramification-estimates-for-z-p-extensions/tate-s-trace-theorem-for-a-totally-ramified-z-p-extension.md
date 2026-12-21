# Tate's trace theorem for a totally ramified Z_p-extension

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $\bar K$ an algebraic closure, $v_K$ the valuation of $\bar K$ with $v_K(K^\times) = \mathbb{Z}$, and $K_\infty \subset \bar K$ a totally ramified Galois extension of $K$ with $\Gamma = \operatorname{Gal}(K_\infty/K) \cong \mathbb{Z}_p$. For a subfield $F$ of $\bar K$ write $\mathcal{O}_F$ and $\mathfrak{m}_F$ for its elements of valuation $\ge 0$ and $> 0$. Then for every finite extension $L$ of $K_\infty$ in $\bar K$ and every field $M$ with $K_\infty \subseteq M \subseteq L$,

$$\operatorname{Tr}_{L/M}(\mathcal{O}_L) \supseteq \mathfrak{m}_M.$$

For $M = K_\infty$ this is Fontaine–Ouyang's Proposition 1.95; their Remark 1.97 notes that it remains true for any such $M$. Brinon and Conrad state it (Theorem 13.1.2, Tate) for every infinitely ramified Galois extension whose group is isomorphic to $\mathbb{Z}_p$ near the identity, which covers $M$ over a finite extension $K'$ of $K$ in $M$ with $M = K'K_\infty$ (their Example 13.1.4: $M$ is then a totally ramified $\mathbb{Z}_p$-extension of a finite layer).

## Depends on

None among the pages.

## Proof depends on

- [The different in a tower through the upper numbering](different-in-a-tower-through-the-upper-numbering.md), for (1.55) applied to $L_n \supseteq K_n \supseteq K$, where $L = L_0K_\infty$ and $L_n = L_0K_n$
- [Ramification of totally ramified Z_p-extensions](../ramification-of-totally-ramified-z-p-extensions.md), for (1.68), which gives $\int_{-1}^{h} |\operatorname{Gal}(K_n/K)^v|^{-1}\,dv \to 0$ as $n \to \infty$, hence $v_K(\mathfrak{D}_{L_n/K_n}) \to 0$
- [The upper numbering is compatible with quotients](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-and-quotients.md), for $\operatorname{Gal}(L_n/K)^v = \operatorname{Gal}(K_n/K)^v$ for $v \ge h$, where $\operatorname{Gal}(L_0/K)^v = 1$ for $v \ge h$, through the compatibility of the upper numbering with quotients
- [Trace of powers of the maximal ideal](../../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/map-trace-maximal-ideal-zpow.md), which turns $v_K(\mathfrak{D}_{L_n/K_n}) \to 0$ into the inclusion
- the reduction, after replacing $K$ by some $K_n$, to $L = L_0K_\infty$ with $L_0/K$ finite Galois and linearly disjoint from $K_\infty$ over $K$, and for general $M$ the same statement over a finite extension $K'$ of $K$ with $M = K'K_\infty$ (Galois theory of finite extensions)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.2, p. 37 (setting, (1.68)); Proposition 1.95 with its proof (by (1.55), (1.68) and Corollary 1.79), p. 37; Remark 1.97, p. 38.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Theorem 13.1.2 (Tate), p. 199 ("For any finite extension $M/K_\infty$, the image of the trace map $\mathrm{Tr}_{M/K_\infty} : \mathcal{O}_M \to \mathcal{O}_{K_\infty}$ contains $\mathfrak{m}_{K_\infty}$"); Example 13.1.4, p. 199.
