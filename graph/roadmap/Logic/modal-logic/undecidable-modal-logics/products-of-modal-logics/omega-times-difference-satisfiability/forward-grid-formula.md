# The forward grid formula

In the [bimodal formulas](../products-of-linear-orders-and-difference-frames.md), built from propositional variables with $\neg$, $\wedge$, $\Diamond_0$ and $\Diamond_1$, write $\vee$, $\to$ and $\leftrightarrow$ for the usual abbreviations, $\bot := P \wedge \neg P$ for a propositional variable $P$, $\top := \neg\bot$, $\Box_i\varphi := \neg\Diamond_i\neg\varphi$, and

$$
\Diamond_i^+\varphi := \varphi \vee \Diamond_i\varphi,
\qquad
\Box_i^+\varphi := \varphi \wedge \Box_i\varphi
\qquad (i = 0, 1).
$$

On a product frame, $\Diamond_0$ moves along the first, horizontal coordinate and $\Diamond_1$ along the second, vertical coordinate. For two distinct propositional variables $c$ and $d$, the *forward grid formula* is

$$
\mathsf{grid}^{fw} := c \wedge \Box_0^+\Diamond_1\bigl(d \wedge \Diamond_0 c \wedge \neg\Diamond_0\Diamond_0 c\bigr).
$$

## Remarks

The thesis writes $\Diamond_h$, $\Box_h$ for $\Diamond_0$, $\Box_0$ and $\Diamond_v$, $\Box_v$ for $\Diamond_1$, $\Box_1$, and the formula as $c \wedge \Box^+_h\Diamond_v(d \wedge \Diamond_h c \wedge \neg\Diamond_h\Diamond_h c)$, formula (8.8) (p. 116). The page adds that $c$ and $d$ are distinct.

## Depends on

- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, p. 116, formula (8.8).
- C. Hampson and A. Kurucz, "Undecidable propositional bimodal logics and one-variable first-order linear temporal logics with counting", *ACM Transactions on Computational Logic* 16(3):1–36, 2015, doi:10.1145/2757285; read as arXiv:1407.1386v3, <https://arxiv.org/abs/1407.1386v3>, whose page numbers are used: Section 2.1, p. 4, the abbreviations $\vee$, $\to$, $\leftrightarrow$, $\bot$, $\top$, $\Box_i$, $\Diamond_i^+$ and $\Box_i^+$.
