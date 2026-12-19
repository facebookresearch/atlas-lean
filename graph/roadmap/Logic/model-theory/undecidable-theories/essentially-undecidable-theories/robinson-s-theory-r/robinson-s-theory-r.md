# Robinson's theory R

Robinson's theory $\mathsf R$ is the theory in the [language of arithmetic](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md), with the function symbols $0$, $S$, $+$ and $\cdot$ and equality, axiomatized by the following sentences, one for each choice of the natural numbers $m$ and $n$, where $\underline n$ is the [numeral](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$, and $u \leqslant t$ abbreviates $\exists z\, (z + u = t)$ for a variable $z$ that occurs in neither $u$ nor $t$:

1. $\underline m + \underline n = \underline{m + n}$;
2. $\underline m \cdot \underline n = \underline{m n}$;
3. $\underline m \neq \underline n$, for $m \neq n$;
4. $\forall x\, \bigl(x \leqslant \underline n \to (x = \underline 0 \vee x = \underline 1 \vee \dots \vee x = \underline n)\bigr)$;
5. $\forall x\, (x \leqslant \underline n \vee \underline n \leqslant x)$.

Here $m + n$ and $m n$ are the sum and the product of $m$ and $n$ in $\mathbb N$.

## Remarks

The source's claims beyond the statement above. Kurahashi and Visser give the axioms as R1–R5 of their Definition 2.1, for $m, n \in \omega$, in the signature $\{0, \mathsf s, +, \times, \leqslant\}$ with $\leqslant$ primitive (pp. 289–290), and note that the signature of Tarski, Mostowski and Robinson, *Undecidable Theories*, has no symbol $\leqslant$, the formula $x \leqslant y$ being an abbreviation of $\exists z\, z + x = y$ there (p. 290). Visser says the same in his Remark 1: the original R has no $<$ in its language, and Tarski, Mostowski and Robinson define $u \leq t$ as $\exists w\, w + u = t$ (p. 532). The page states this original version, with $\leqslant$ read as the abbreviation; Kurahashi and Visser note that the original theory is strictly stronger than their own $\mathsf R$, with $\leqslant$ primitive (p. 290).

## Depends on

- [Language of arithmetic](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)

## Proof depends on

None.

## Sources

- T. Kurahashi and A. Visser, "Certified $\Sigma_1$-sentences", *The Journal of Symbolic Logic* 91(1):288–316, 2026, doi:10.1017/jsl.2024.84; read in the publisher's open-access PDF, with its page numbers: Section 2, Definition 2.1 and the remarks after it, pp. 289–290.
- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, doi:10.1007/s00153-024-00911-y; read in the publisher's open-access PDF, with its page numbers: Section 2.2, Remark 1, p. 532.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter II, pp. 37–73: the original definition, cited through the two papers above; not read.
