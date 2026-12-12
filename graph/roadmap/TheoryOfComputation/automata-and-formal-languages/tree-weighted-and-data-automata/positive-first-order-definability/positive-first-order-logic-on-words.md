# Positive first-order logic on words

The formulas of *positive first-order logic* $\mathrm{FO}^+$ over an alphabet $A$ are

$$
\varphi,\psi ::= {\uparrow}a(x)\mid x\le y\mid x<y\mid \varphi\vee\psi\mid\varphi\wedge\psi\mid\exists x.\varphi\mid\forall x.\varphi,
$$

for letters $a\in A$ and variables $x, y$. There is no negation. Their [satisfaction](realize.md) in a word, the [letter sets ${\uparrow}a$](up-letter.md), the [order on words](word-le.md), [monotone languages](is-monotone.md) and [$\mathrm{FO}^+$-definability](is-foplus-definable.md) have pages of their own.

## Remarks

The source's claims beyond the statement above. (not read; unverified) Remark 3.2 (Section 3.1): "In the powerset alphabet framework where $A=\mathcal P(P)$, we can naturally view FO⁺ as the negation-free fragment of first-order logic, by having atomic predicates $a^\uparrow(x)$ range directly over P instead of $A=\mathcal P(P)$." Section 1 (Contributions): "This proof uses a variant of Ehrenfeucht-Fraïssé games that characterizes FO⁺-definability, introduced in [Stol95], and instantiated here on finite words." Theorem 4.1 (Section 4.1): "There is an FO-definable monotone language K on a powerset alphabet that is not FO⁺-definable." Lemma 3.5 (Section 3.2) is stated on [FO⁺-definable languages are monotone and first-order definable](fo-plus-definable-monotone.md).

## Sources

- Denis Kuperberg, "Positive First-order Logic on Words and Graphs", *Logical Methods in Computer Science* 19(3), 2023, paper 7, doi:[10.46298/lmcs-19(3:7)2023](https://doi.org/10.46298/lmcs-19(3:7)2023); numbering of arXiv:2201.11619v5 ([arXiv](https://arxiv.org/abs/2201.11619v5)): Section 3.1 (syntax of $\mathrm{FO}^+$).
