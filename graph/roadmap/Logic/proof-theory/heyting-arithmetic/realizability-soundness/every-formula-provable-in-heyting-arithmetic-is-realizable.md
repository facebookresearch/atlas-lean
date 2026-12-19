# Every formula provable in Heyting arithmetic is realizable

Fix a numbering $(e, x_1, \dots, x_k) \mapsto \{e\}(x_1, \dots, x_k)$ ($k \ge 1$) of the partial recursive functions satisfying the enumeration and primitive recursive $S^m_n$ properties of [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md), and interpret [Kleene realizability](../kleene-realizability-interpretation.md) using its unary ($k = 1$) application $a \mapsto \{e\}(a)$. Let $\varphi$ be a formula of the language of [Heyting arithmetic](../heyting-arithmetic.md). If $\mathrm{HA} \vdash \varphi$, then $\varphi$ is realizable (with respect to that numbering): if $\varphi$ is closed, some natural number realizes $\varphi$; if the free variables of $\varphi$ are the distinct variables $x_1, \dots, x_k$ with $k \ge 1$, there is a total recursive function $f$ of $k$ arguments such that, for all $n_1, \dots, n_k \in \mathbb{N}$, the number $f(n_1, \dots, n_k)$ realizes the closed formula $\varphi(\underline{n_1}, \dots, \underline{n_k})$, where $\underline{n}$ is the [numeral](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$.

## Remarks

Sørensen and Urzyczyn's Definition 11.5.1 defines realizability for closed formulas of the language of arithmetic (p. 176), and their Theorem 11.5.2 (p. 178) applies it to the formulas of HA, whose language has a function symbol for each primitive recursive function (Section 11.4, p. 174); the page reads a closed atomic formula of that language as true when it holds in $\mathbb{N}$ with each such symbol read as its function. The notes' numeral of $n$ is the term $1 + 1 + \dots + 1$ with $n$ copies of $1$ (Section 11.1, p. 169), in their signature with $1$ in place of a successor symbol; the page uses the numerals of [Numerals](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md), built from $0$ and $S$, as [Kleene realizability interpretation](../kleene-realizability-interpretation.md) does. The proof translates a natural deduction derivation of $\mathrm{HA} \vdash \varphi$ into a derivation of $\mathrm{HA}_H \vdash \varphi$ and applies soundness for [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md) with the same fixed numbering.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Kleene realizability interpretation](../kleene-realizability-interpretation.md)
- [Numerals](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md)

## Proof depends on

- [Equivalence of Hilbert-style and natural deduction Heyting arithmetic](equivalence-of-hilbert-style-and-natural-deduction-heyting-arithmetic.md)
- [Every formula provable in Hilbert-style Heyting arithmetic is realizable](every-formula-provable-in-hilbert-style-heyting-arithmetic-is-realizable.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998, with their page numbers: Section 11.5, pp. 176–178 (Definition 11.5.1 and the definition of a realizable formula after it, the notation for partial recursive functions, and Theorem 11.5.2 with its proof sketch); Section 11.4, p. 174 (the language of HA); Section 9.3, Theorem 9.3.6, p. 149 (equivalence of natural deduction and Hilbert-style proof systems).
- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 1.2, pp. 577–578; Section 7.1, Theorem 7.1, pp. 584–585.
- J. van Oosten, "Realizability: a historical essay", *Mathematical Structures in Computer Science* 12(3):239–263, 2002, doi:10.1017/S0960129502003626, read in the author's revised manuscript dated October 2000, <https://webspace.science.uu.nl/~ooste110/realizability/history.pdf>: Section 1.2, pp. 5–6.
