# Robinson's theory R

Robinson's theory $\mathsf R$ is the theory in the [language of arithmetic](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md), with the function symbols $0$, $S$, $+$ and $\cdot$ and equality, axiomatized by the following sentences, one for each choice of the natural numbers $m$ and $n$, where $\underline n$ is the [numeral](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$, and $u \leqslant t$ abbreviates $\exists z\, (z + u = t)$ for a variable $z$ that occurs in neither $u$ nor $t$:

1. $\underline m + \underline n = \underline{m + n}$;
2. $\underline m \cdot \underline n = \underline{m n}$;
3. $\underline m \neq \underline n$, for $m \neq n$;
4. $\forall x\, \bigl(x \leqslant \underline n \to (x = \underline 0 \vee x = \underline 1 \vee \dots \vee x = \underline n)\bigr)$;
5. $\forall x\, (x \leqslant \underline n \vee \underline n \leqslant x)$.

Here $m + n$ and $m n$ are the sum and the product of $m$ and $n$ in $\mathbb N$.

## Remarks

The source defines: "Definition 2.1 (The theory R). The theory R is axiomatized by the following sentences: For $m, n \in \omega$, R1. $\underline m + \underline n = \underline{m + n}$ R2. $\underline m \times \underline n = \underline{m \times n}$ R3. $\underline m \neq \underline n$ (if $m \neq n$) R4. $\forall x\, \bigl(x \leqslant \underline n \to \bigvee_{i \leqslant n} x = \underline i\bigr)$ R5. $\forall x\, (x \leqslant \underline n \vee \underline n \leqslant x)$." (Kurahashi and Visser, pp. 289–290), in the signature $\{0, \mathsf s, +, \times, \leqslant\}$, and it describes the original theory of Tarski, Mostowski and Robinson: "The signature adopted in [15] does not contain the symbol $\leqslant$ and the formula $x \leqslant y$ is introduced as the abbreviation for $\exists z\, z + x = y$." (p. 290), where [15] is *Undecidable Theories*. Visser writes the same: "The original version of R in [1] did not have $<$ in the language. Tarski, Mostowski and Robinson used $\leq$ as a defined symbol with the following definition: $u \leq t$ iff $\exists w\, w + u = t$." (Visser, Remark 1, p. 532). The page states this original version, with $\leqslant$ read as the abbreviation; Kurahashi and Visser's own $\mathsf R$, with $\leqslant$ primitive, is "strictly weaker than the original" (p. 290).

## Depends on

- [Language of arithmetic](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)

## Proof depends on

None.

## Sources

- T. Kurahashi and A. Visser, "Certified $\Sigma_1$-sentences", *The Journal of Symbolic Logic* 91(1):288–316, 2026, doi:10.1017/jsl.2024.84; read in the publisher's open-access PDF, with its page numbers: Section 2, Definition 2.1 and the remarks after it, pp. 289–290.
- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, doi:10.1007/s00153-024-00911-y; read in the publisher's open-access PDF, with its page numbers: Section 2.2, Remark 1, p. 532.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, Studies in Logic and the Foundations of Mathematics 13, North-Holland, 1953, Chapter II, pp. 37–73: the original definition, cited through the two papers above; not read.
