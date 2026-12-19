# A Q¹K formula with no uniform interpolant in the signature of a, p₁ and p₂

Let the formulas, $\mathsf{Q^1K}$ and uniform interpolants be as on the page on [one-variable first-order modal logics](../one-variable-first-order-modal-logics-q1k-and.md). Let $a$, $p_1$, $p_2$ and $b$ be pairwise distinct predicate symbols, let $\sigma = \{a, p_1, p_2\}$, and let

$$\varphi_0 = \forall x\,\bigl(\Diamond a(x) \to \Diamond(p_1(x) \wedge b(x))\bigr) \wedge \Box\forall x\,\bigl(p_1(x) \wedge b(x) \to \exists x\,(p_2(x) \wedge b(x))\bigr) \wedge \forall x\,\bigl(\Diamond(p_2(x) \wedge b(x)) \to \Diamond(p_1(x) \wedge b(x))\bigr).$$

Then $\Diamond a(x) \wedge \varphi_0$ has no $\sigma$-uniform interpolant in $\mathsf{Q^1K}$: there is no formula $\varrho$ with $\mathrm{sig}(\varrho) = \sigma$ such that $\Diamond a(x) \wedge \varphi_0$ is a strong $\mathsf{Q^1K}$-conservative extension of $\varrho$.

## Remarks

The source's claims beyond the statement above. The source states this result as Example 7.8 (Section 7, p. 6:41), in a notation that omits the variable $x$, and presents it as an adaptation of Example 5.4 to $\mathsf{Q^1K}$ (p. 6:41). The page adds the assumption that $a$, $p_1$, $p_2$ and $b$ are pairwise distinct.

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Proof depends on


- [Finite chain models for the Q¹S5 uniform interpolation counterexample](q1s5-uniform-interpolation-finite-chain-models.md)

## Expansion

The [finite chain models from Example 5.4](q1s5-uniform-interpolation-finite-chain-models.md) supply the models before the new root is added. The proof in Example 7.8 (pp. 6:41–6:42) still needs four results: define the formulas $\chi_s$ with fresh markers and show that $\Diamond a(x) \wedge \varphi_0$ entails each one; construct the rooted models $\mathfrak M_s$ using (7.10)–(7.12) and show that $(r,0)$ satisfies $\chi_{s'}$ for $0<s'<s$ but not $\chi_s$; show that the nonprincipal ultraproduct satisfies $\Diamond a(x) \wedge \neg\varrho$ at the point represented by $(r,0)$ for any putative uniform interpolant $\varrho$; and interpret $b$ in that ultraproduct so that $\varphi_0$ holds at the same point. The [Q¹S5 counterexample](q1s5-formula-without-uniform-interpolant.md) shares the need for a statement of Łoś's theorem for constant-domain models.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 3, p. 6:10 (uniform interpolants), Section 5, p. 6:28 (Example 5.4), and Section 7, pp. 6:41–6:42 (Example 7.8 and its proof).
