# The grid formula for δ-products with a K component

In the formulas of [δ-products](../delta-products-of-modal-logics.md), built from propositional variables and the diagonal constant $\delta$ with $\neg$, $\wedge$, $\Box_h$ and $\Box_v$, use $\vee$, $\to$ and $\leftrightarrow$ as the usual abbreviations, write $\bot := P \wedge \neg P$ for a propositional variable $P$, $\Diamond_i\varphi := \neg\Box_i\neg\varphi$ and

$$
\Diamond^+_i\varphi := \varphi \vee \Diamond_i\varphi,
\qquad
\Box^+_i\varphi := \varphi \wedge \Box_i\varphi
\qquad (i = h, v).
$$

The *grid formula* is the conjunction

$$
\mathsf{grid} := \Box^+_v\Diamond_h\delta \;\wedge\; \Box_h\Diamond_v(\Diamond_h\delta \wedge \Box_h\delta).
$$

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, p. 460, the abbreviations $\vee$, $\to$, $\leftrightarrow$, $\bot$, $\Diamond_i$, $\Diamond^+_i$ and $\Box^+_i$; Section 5, p. 468, the formula $\mathsf{grid}$, the conjunction of formulas (6) and (7).
