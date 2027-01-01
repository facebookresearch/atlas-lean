# Perinormality under a valuation residue map onto the fraction field of a domain

Let $D$ be an integral domain and write $k=\operatorname{Frac}(D)$. Take a valuation domain $V$ with maximal ideal $M$, together with an identification $V/M\cong k$. Composing the quotient map with this identification gives the residue map $\pi:V\to k$. The ring in question is the inverse image

$$R=\{v\in V:\pi(v)\in D\}.$$

Thus $D$ is viewed inside $k$, not necessarily inside $V$.

For an inclusion $A\subseteq B$, **going-down** means that if $\mathfrak p\subseteq\mathfrak q$ are primes of $A$ and $Q$ is a prime of $B$ contracting to $\mathfrak q$, some prime contained in $Q$ contracts to $\mathfrak p$. An overring of a domain $A$ is a subring of $\operatorname{Frac}(A)$ containing $A$. Say $A$ is **perinormal** when a local overring $(T,\mathfrak n)$ satisfying going-down over $A$ must equal $A_{\mathfrak n\cap A}$ inside the fraction field.

**Epstein–Shapiro, Theorem 2.7.** For the residue pullback above, $R$ is perinormal exactly when $D$ is perinormal.

## Depends on


- Use [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md) in the commutative ring setting. [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) supplies the field containing $D$.
- A valuation domain contains $x$ or $x^{-1}$ for each nonzero $x$ in its fraction field. It is a [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md); the map here has target the [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), identified with $k$.
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) specifies the ideals in the going-down test. [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md) describes the primes after localization.
- Definition 2.1 (p. 2) uses **relative perinormality** of an inclusion $A\subseteq B$: for each prime $\mathfrak p$ of $A$, a local intermediate ring between $A_{\mathfrak p}$ and $(A\setminus\mathfrak p)^{-1}B$ that satisfies going-down over $A_{\mathfrak p}$ and whose maximal ideal contracts to $\mathfrak p A_{\mathfrak p}$ must be $A_{\mathfrak p}$ itself. For a domain the absolute notion takes $B=\operatorname{Frac}(A)$.
- [Relative perinormality of a ring inclusion](relative-perinormality.md)

## Proof depends on


- Lemma 2.2 identifies primes and localizations away from $M$; for a local going-down overring of $D$ that is not a localization, its residue pullback satisfies going-down by this identification off $M$ and by passage to the quotient over $M$, but cannot be a localization of $R$ since reducing modulo $M$ would give a localization of $D$ (pp. 2, 4).
- Conversely, assume $D$ is perinormal and let $T$ be a local going-down overring of $R$ with center $P$: if $M\not\subseteq P$, then $R_P$ is a localization of $V$ and its valuation property gives $T=R_P$; if $M\subseteq P$, the inverse test puts $T$ inside $V$ and Proposition 2.3 gives $T=R_P$ by lifting relative perinormality from $D\subseteq k$ to $R\subseteq V$ (pp. 2–5).
- [Lifting relative perinormality at a prime containing a common ideal](relative-perinormality-at-quotient-centers.md)
- [Localization of a residue pullback descends to the base domain](residue-descent-of-localization.md)
- [A local overring centered over the residue kernel lies in the valuation domain](overring-centered-over-residue-kernel.md)

## Expansion

Assemble both implications for $R=\pi^{-1}(D)$. For reflection, start with a local going-down overring of $D$ that is not a localization. Show that its inverse image is a local overring of $R$, including the common fraction-field identification with $V$. Prove going-down for the lifted inclusion: use the prime correspondence away from $M$ when the lower prime does not contain $M$, and use prime correspondence in the quotients by $M$ when it does. Apply localization descent to exclude a localization of $R$. For preservation, at a center $P$ not containing $M$, identify $R_P$ with the corresponding localization of $V$ and show that the valuation property forces the local overring at that center to equal $R_P$. At a center containing $M$, use containment in $V$, identify $R/M$ with $D$ and $V/M$ with $k$, and check the localized going-down and center hypotheses to apply relative perinormality at the common-ideal center.

## Related results

- [Perinormality tested by contraction of prime ideals](https://github.com/facebookresearch/atlas-lean/blob/b418bad441b7cf645e41d3fa8b13235ed7e44439/graph/roadmap/RingTheory/integral-extensions/krull-cohen-seidenberg-theory/spectral-tests-for-perinormality/contraction-after-localization.md) gives a spectral test under universal catenarity and Noetherianity; those hypotheses are not needed for this residue pullback.

## Sources

- Neil Epstein and Jay Shapiro, *Perinormality in pullbacks*, *Journal of Commutative Algebra* **11** (2019), no. 3, 341–362. DOI `10.1216/JCA-2019-11-3-341`; Zbl 1430.13030. Locators for [arXiv:1511.06473v2](https://arxiv.org/abs/1511.06473v2): local overrings and perinormality, p. 1; Definition 2.1, Lemma 2.2 and Proposition 2.3, pp. 2–3; Theorem 2.7 and proof, pp. 4–5.
