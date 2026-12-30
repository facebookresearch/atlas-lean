# Robinson's arithmetic Q with a defined order symbol

Let $\mathcal L_A$ extend the [language of arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md) with a binary relation symbol $<$. Write $x'$ for $Sx$ and $\times$ for $\cdot$. Thus the other nonlogical symbols are the constant $0$, unary successor and binary addition and multiplication. Equality is logical. The [numeral](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) $\overline n$ is $0$ followed by $n$ successor marks, for $n\in\mathbb N$.

**Definition.** Robinson's arithmetic $\mathbf Q$ in $\mathcal L_A$ is axiomatized by the universal closures of the following formulas, in the order of *The Open Logic Text*:

$$
\begin{aligned}
Q_1 &: \quad x'=y' \to x=y, \\
Q_2 &: \quad 0\ne x', \\
Q_3 &: \quad x=0 \lor \exists y\,(x=y'), \\
Q_4 &: \quad x+0=x, \\
Q_5 &: \quad x+y'=(x+y)', \\
Q_6 &: \quad x\times 0=0, \\
Q_7 &: \quad x\times y'=(x\times y)+x, \\
Q_8 &: \quad x<y \leftrightarrow \exists z\,(z'+x=y).
\end{aligned}
$$

In the numbering of [Robinson's arithmetic Q without order](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md), the first seven clauses correspond respectively to axioms 2, 1, 7, 3, 4, 5 and 6. Here $Q_2$ writes the disequality in the opposite order and $Q_3$ uses a disjunction in place of the implication from $x\ne 0$. For the [extension by a defined relation symbol](extension-by-defined-relation-symbol.md), the translation of an atom $s<t$ back to the smaller language is $\exists z\,(S z+s=t)$, with $z$ fresh for both terms.

## Depends on

- [Language of arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/arithmetic-language.md)
- [Numerals](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Robinson's arithmetic Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)

## Proof depends on

None.

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0: [language and axiomatization](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/introduction/definitions.tex#L27-L121), lines 27–32 and 103–121; [axioms and numerals](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/introduction.tex#L27-L44), lines 27–44. The defining formula for the translation is that of $Q_8$.
- For the comparison of presentations: `Cslib.Logic.FOL.Arithmetic.QTheory` and `qAxiomOne` through `qAxiomSeven` in `library/CSLibExt/Logics/FirstOrder/Arithmetic.lean`, lines 138–172.
