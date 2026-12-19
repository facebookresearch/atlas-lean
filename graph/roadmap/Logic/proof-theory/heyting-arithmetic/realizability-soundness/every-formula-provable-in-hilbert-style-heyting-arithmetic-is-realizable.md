# Every formula provable in Hilbert-style Heyting arithmetic is realizable

Fix a numbering $(e, x_1, \dots, x_k) \mapsto \{e\}(x_1, \dots, x_k)$ ($k \ge 1$) of the partial recursive functions satisfying the enumeration and primitive recursive $S^m_n$ properties of [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md), and interpret [Kleene realizability](../kleene-realizability-interpretation.md) using its unary ($k = 1$) application $a \mapsto \{e\}(a)$. Let $\varphi$ be a formula of the language of [Heyting arithmetic](../heyting-arithmetic.md). If $\mathrm{HA}_H \vdash \varphi$ in [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md), then $\varphi$ is realizable (with respect to that numbering): if $\varphi$ is closed, some natural number realizes $\varphi$; if the free variables of $\varphi$ are the distinct variables $x_1, \dots, x_k$ with $k \ge 1$, there is a total recursive function $f$ of $k$ arguments such that, for all $n_1, \dots, n_k \in \mathbb{N}$, the number $f(n_1, \dots, n_k)$ realizes the closed formula $\varphi(\underline{n_1}, \dots, \underline{n_k})$, where $\underline{n}$ is the [numeral](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$.

## Remarks

This is the soundness theorem proved directly by induction on the length of a derivation $\psi_1, \dots, \psi_n$ from the empty context in $\mathrm{HA}_H$, with the generalized induction hypothesis that every formula $\psi_i$ in the derivation (closed or with free variables) is realizable. For the two implicational axiom schemes, Kleene's $S^m_n$ theorem supplies the primitive recursive functions $s$, $t$ and $u$ assumed by [Realizer of the axiom scheme A → B → A](../realizer-of-the-first-implicational-axiom-scheme.md) and [Realizer of the axiom scheme (A → B → C) → (A → B) → A → C](../realizer-of-the-second-implicational-axiom-scheme.md), giving a single constant realizer for every closed instance and hence a constant realizer function when free variables occur.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md)
- [Kleene realizability interpretation](../kleene-realizability-interpretation.md)
- [Numerals](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)
- [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md)

## Proof depends on

- [Realizer of the axiom scheme A → B → A](../realizer-of-the-first-implicational-axiom-scheme.md)
- [Realizer of the axiom scheme (A → B → C) → (A → B) → A → C](../realizer-of-the-second-implicational-axiom-scheme.md)
- [Term-value invariance of Kleene realizability](term-value-invariance-of-kleene-realizability.md)
- [Kleene's enumeration and s-m-n theorems](../../../../TheoryOfComputation/computability/kleene-normal-form-and-smn-theorem.md)
- [No number realizes ⊥](../no-number-realizes-falsum.md)
- [Realizer of the induction axiom scheme](realizer-of-the-induction-axiom-scheme.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 11.5, Theorem 11.5.2, p. 178, with Definition 11.5.1 and pp. 176–177.
- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 7.1, Theorem 7.1, pp. 584–585.
- J. van Oosten, "Realizability: a historical essay", *Mathematical Structures in Computer Science* 12(3):239–263, 2002, doi:10.1017/S0960129502003626, read in the author's revised manuscript dated October 2000, <https://webspace.science.uu.nl/~ooste110/realizability/history.pdf>: Section 1.2, pp. 5–6.
- J. Moschovakis, *Intuitionistic Logic*, The Stanford Encyclopedia of Philosophy, substantive revision 16 December 2022, <https://plato.stanford.edu/entries/logic-intuitionistic/>: Section 5.2 (Nelson's theorem, crediting D. Nelson, *Transactions of the American Mathematical Society* 61, 1947, pp. 307–368 (not read; unverified)).
- J. R. Moschovakis and G. Vafeiadou, "Intuitionistic Mathematics and Logic", arXiv:2003.01935v1, <https://arxiv.org/abs/2003.01935v1> (authors' English translation of the Greek chapter in D. Anapolitanos, ed., *Stigmes kai Diarkeies*, Nefeli, 2009): Section 3.2, p. 10 (Nelson's theorem).
