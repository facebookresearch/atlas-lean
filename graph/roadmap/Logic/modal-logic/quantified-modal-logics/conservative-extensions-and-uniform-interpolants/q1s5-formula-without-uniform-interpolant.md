# A Q¹S5 formula with no uniform interpolant in the signature of a, p₁ and p₂

Let the formulas, $\mathsf{Q^1S5}$ and uniform interpolants be as on the page on [one-variable first-order modal logics](../one-variable-first-order-modal-logics-q1k-and.md). Let $a$, $p_1$, $p_2$ and $b$ be pairwise distinct predicate symbols, let $\sigma = \{a, p_1, p_2\}$, and let

$$\varphi_0 = \Box\forall x\,\bigl(a(x) \to \Diamond(p_1(x) \wedge b(x))\bigr) \wedge \Box\forall x\,\bigl(p_1(x) \wedge b(x) \to \exists x\,(p_2(x) \wedge b(x))\bigr) \wedge \Box\forall x\,\bigl(p_2(x) \wedge b(x) \to \Diamond(p_1(x) \wedge b(x))\bigr).$$

Then $a(x) \wedge \varphi_0$ has no $\sigma$-uniform interpolant in $\mathsf{Q^1S5}$: there is no formula $\varrho$ with $\mathrm{sig}(\varrho) = \sigma$ such that $a(x) \wedge \varphi_0$ is a strong $\mathsf{Q^1S5}$-conservative extension of $\varrho$.

## Remarks

The source states, in its notation, which omits the variable $x$: "Example 5.4. Suppose $\sigma = \{a, p_1, p_2\}$ and $\varphi_0 = \Box\forall\bigl(a \to \Diamond(p_1 \wedge b)\bigr) \wedge \Box\forall\bigl(p_1 \wedge b \to \exists(p_2 \wedge b)\bigr) \wedge \Box\forall\bigl(p_2 \wedge b \to \Diamond(p_1 \wedge b)\bigr)$. To show that $a \wedge \varphi_0$ has no $\sigma$-uniform interpolant in $\mathsf{Q^1S5}$, …" (Section 5, p. 6:28). It introduces the predicate symbols as "fresh predicates $a, b, p_1, p_2$" where it uses the example in the proof of Theorem 5.1 (ii) (p. 6:28). The page adds the assumption that $a$, $p_1$, $p_2$ and $b$ are pairwise distinct.

The source's claims beyond the statement above. "The undecidability proof for the UIEP merges the counterexample to the UIP from Example 5.4 below with the formulas constructed to prove the undecidability of CEP above." (p. 6:28).

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Proof depends on

None.

## Expansion

The source's proof (p. 6:28) has four steps, each of which a good expansion states on a page of its own: that $\models_{\mathsf{Q^1S5}} a \wedge \varphi_0 \to \Diamond\chi_r$ for every $r > 0$, where $\chi_0 = \top$ and $\chi_{r+1} = p_1 \wedge \exists(p_2 \wedge \Diamond\chi_r)$; that the model $\mathfrak M_r$ with $W_r = D_r = \{0, \dots, r-1\}$, in which $a$ is true at $(0, 0)$, $p_1$ at $(k, k-1)$ and $p_2$ at $(k, k)$ for $0 < k < r$, satisfies $\Diamond\chi_{r'}$ at $(0, 0)$ for every $r' < r$ but not $\Diamond\chi_r$; that an ultraproduct of the models $\mathfrak M_r$ over a non-principal ultrafilter on $\omega \setminus \{0\}$ makes $a \wedge \neg\varrho$ true at the point given by $(0, 0)$, by the properties of ultraproducts the source cites from C. C. Chang and H. J. Keisler, *Model Theory*, Elsevier, 1998; and that $b$ can be interpreted in that ultraproduct so as to make $\varphi_0$ true there. No page states Łoś's theorem for constant-domain models. Mathlib states it for first-order structures as `FirstOrder.Language.Ultraproduct.realize_formula_cast` in `Mathlib.ModelTheory.Ultraproducts`, and the source's standard translation of these formulas into first-order logic (Section 2, p. 6:6) connects the two.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 2, pp. 6:5–6:6 (formulas and the standard translation), Section 3, p. 6:10 (uniform interpolants), and Section 5, p. 6:28 (Example 5.4 and its proof).
