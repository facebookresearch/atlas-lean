# Realizer of the induction axiom scheme

Fix a numbering $(e, x_1, \dots, x_k) \mapsto \{e\}(x_1, \dots, x_k)$ ($k \ge 1$) of the partial recursive functions satisfying the enumeration and primitive recursive $S^m_n$ properties of [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md), and interpret [Kleene realizability](../kleene-realizability-interpretation.md) using its unary ($k = 1$) application $a \mapsto \{e\}(a)$. There exists a single natural number $e_{\mathrm{ind}}$ (independent of the formula) such that, for every formula $\varphi$ of the language of [Heyting arithmetic](../heyting-arithmetic.md) with at most the single variable $x$ free, $e_{\mathrm{ind}}$ realizes the closed induction axiom

$$\varphi[x := 0] \wedge \forall x\, (\varphi \to \varphi[x := Sx]) \to \forall x\, \varphi.$$

Consequently, every instance of the induction axiom scheme of [Heyting arithmetic](../heyting-arithmetic.md), including instances with free parameters $y_1, \dots, y_k$ ($k \ge 1$), is realizable (by the constant function with value $e_{\mathrm{ind}}$).

## Remarks

Troelstra (Section 7.1, p. 585) proves the induction case of the soundness theorem by constructing a recursive operation $t$ satisfying $t \bullet 0 \simeq \mathbf{p}_0 x$ and $t \bullet (Sy) \simeq (\mathbf{p}_1 x) \bullet y \bullet (t \bullet y)$ via the recursion theorem, and checking by induction on $y$ that $t$ produces a realizer of $\varphi[x := \underline{y}]$. The case where $x$ is not free in $\varphi$ is included without change.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Kleene realizability interpretation](../kleene-realizability-interpretation.md)
- [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md)

## Proof depends on

- [Kleene's recursion theorem with primitive recursive index](../../../../TheoryOfComputation/computability/kleene-s-recursion-theorem/kleene-recursion-theorem.md)

## Sources

- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 7.1, Theorem 7.1, pp. 584–585 (the induction case of the Soundness theorem via the recursion theorem).
- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 11.2, p. 170 (the induction scheme); Section 11.5, Definition 11.5.1 and Theorem 11.5.2, pp. 176–178.
