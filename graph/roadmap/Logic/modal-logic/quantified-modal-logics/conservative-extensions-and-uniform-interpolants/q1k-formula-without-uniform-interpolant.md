# A Q¹K formula with no uniform interpolant in the signature of a, p₁ and p₂

Let the formulas, $\mathsf{Q^1K}$ and uniform interpolants be as on the page on [one-variable first-order modal logics](../one-variable-first-order-modal-logics-q1k-and.md). Let $a$, $p_1$, $p_2$ and $b$ be pairwise distinct predicate symbols, let $\sigma = \{a, p_1, p_2\}$, and let

$$\varphi_0 = \forall x\,\bigl(\Diamond a(x) \to \Diamond(p_1(x) \wedge b(x))\bigr) \wedge \Box\forall x\,\bigl(p_1(x) \wedge b(x) \to \exists x\,(p_2(x) \wedge b(x))\bigr) \wedge \forall x\,\bigl(\Diamond(p_2(x) \wedge b(x)) \to \Diamond(p_1(x) \wedge b(x))\bigr).$$

Then $\Diamond a(x) \wedge \varphi_0$ has no $\sigma$-uniform interpolant in $\mathsf{Q^1K}$: there is no formula $\varrho$ with $\mathrm{sig}(\varrho) = \sigma$ such that $\Diamond a(x) \wedge \varphi_0$ is a strong $\mathsf{Q^1K}$-conservative extension of $\varrho$.

## Remarks

The source states, in its notation, which omits the variable $x$: "Example 7.8. Let $\varphi_0$ … and let $\sigma = \{a, p_1, p_2\}$. We show that there is no $\sigma$-uniform interpolant of $\Diamond a \wedge \varphi_0$ in $\mathsf{Q^1K}$." (Section 7, p. 6:41), with the display "$\varphi_0 = \forall\bigl(\Diamond a \to \Diamond(p_1 \wedge b)\bigr) \wedge \Box\forall\bigl(p_1 \wedge b \to \exists(p_2 \wedge b)\bigr) \wedge \forall\bigl(\Diamond(p_2 \wedge b) \to \Diamond(p_1 \wedge b)\bigr)$" in place of the ellipsis, and introduces it as "a modification of Example 5.4 for the case of $\mathsf{Q^1K}$" (p. 6:41). The page adds the assumption that $a$, $p_1$, $p_2$ and $b$ are pairwise distinct.

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Proof depends on

None.

## Expansion

The source's proof (pp. 6:41–6:42) has four steps, each of which a good expansion states on a page of its own: that $\models_{\mathsf{Q^1K}} \Diamond a \wedge \varphi_0 \to \chi_s$ for every $s > 0$, for the formulas $\chi_s$ it builds with fresh predicates $a^h_1, \dots, a^h_s$ and $a^v_1, \dots, a^v_s$ (p. 6:41); that the models $\mathfrak M_s$ obtained from those of Example 5.4 by adding a root world $r$ from which every other world is accessible, with the interpretations of (7.10)–(7.12) and of $a^h_i$ and $a^v_i$ (p. 6:42), satisfy $\chi_{s'}$ at $(r, 0)$ for every $s' < s$ but not $\chi_s$; that an ultraproduct of the models $\mathfrak M_s$ over a non-principal ultrafilter on $\omega \setminus \{0\}$ makes $\Diamond a \wedge \neg\varrho$ true at the point given by $(r, 0)$, by the properties of ultraproducts the source cites from C. C. Chang and H. J. Keisler, *Model Theory*, Elsevier, 1998; and that $b$ can be interpreted in that ultraproduct so as to make $\varphi_0$ true there. The page [A Q¹S5 formula with no uniform interpolant in the signature of a, p₁ and p₂](q1s5-formula-without-uniform-interpolant.md) names the same missing statement of Łoś's theorem for constant-domain models.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 3, p. 6:10 (uniform interpolants), Section 5, p. 6:28 (Example 5.4), and Section 7, pp. 6:41–6:42 (Example 7.8 and its proof).
