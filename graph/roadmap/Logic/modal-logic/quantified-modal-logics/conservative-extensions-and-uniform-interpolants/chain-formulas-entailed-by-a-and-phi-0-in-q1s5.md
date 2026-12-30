# Chain formulas entailed by a ∧ φ₀ in Q¹S5

Formulas and $\mathsf{Q^1S5}$ are as on the page [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md). Let $a$, $p_1$, $p_2$ and $b$ be pairwise distinct predicate symbols, and let

$$\varphi_0 = \Box\forall x\,\bigl(a(x) \to \Diamond(p_1(x) \wedge b(x))\bigr) \wedge \Box\forall x\,\bigl(p_1(x) \wedge b(x) \to \exists x\,(p_2(x) \wedge b(x))\bigr) \wedge \Box\forall x\,\bigl(p_2(x) \wedge b(x) \to \Diamond(p_1(x) \wedge b(x))\bigr).$$

The *chain formulas* in $p_1$ and $p_2$ are the formulas $\Diamond\chi_r$, $r \ge 0$, where $\chi_0 = \top$ and

$$\chi_{r+1} = p_1(x) \wedge \exists x\,\bigl(p_2(x) \wedge \Diamond\chi_r\bigr).$$

Then $\models_{\mathsf{Q^1S5}} a(x) \wedge \varphi_0 \to \Diamond\chi_r$ for every $r > 0$.

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Proof depends on

None.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 5, p. 6:28 (Example 5.4 and its proof).
