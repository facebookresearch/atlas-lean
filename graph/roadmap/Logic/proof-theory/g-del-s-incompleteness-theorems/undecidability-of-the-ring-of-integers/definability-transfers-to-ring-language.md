# Relations definable in the standard model of arithmetic are definable in the language of rings

Let $\mathcal{L}_A$ be the language of arithmetic with constant symbol $0$, unary function symbol ${}'$, binary function symbols $+$ and $\times$, and binary relation symbol $<$, with equality, and let $\mathfrak{N} = (\mathbb{N}, 0, {}', +, \times, <)$ be the standard model of arithmetic with numerals $\overline{n} = 0'\cdots'$ ($n$ tick marks), as on [Computable relations are definable in the standard model of arithmetic](computable-relations-are-definable-in-the-standard-model.md). Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality, formulas being built from equations between terms with $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$. Let $\mathcal{N} = (\mathbb{N}, +, \cdot, 0, 1)$ be the natural numbers $\mathbb{N} = \{0, 1, 2, \dots\}$ with their usual addition, multiplication, zero and one, and define the closed $\mathcal{L}_{\mathrm{ring}}$-[terms](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $t_n$ ($n \in \mathbb{N}$) recursively by $t_0 := 0$ and $t_{n+1} := t_n + 1$.

**Lemma.** For every $k \in \mathbb{N}$ and every relation $R \subseteq \mathbb{N}^k$, if $R$ is definable in $\mathfrak{N}$ (there is an $\mathcal{L}_A$-formula $\varphi(x_1, \dots, x_k)$ with free variables among the distinct variables $x_1, \dots, x_k$ such that for all $n_1, \dots, n_k \in \mathbb{N}$, $R(n_1, \dots, n_k)$ holds if and only if $\mathfrak{N} \models \varphi(\overline{n}_1, \dots, \overline{n}_k)$), then $R$ is definable in $\mathcal{N}$: there is an $\mathcal{L}_{\mathrm{ring}}$-formula $\psi(x_1, \dots, x_k)$ with free variables among $x_1, \dots, x_k$ such that for all $n_1, \dots, n_k \in \mathbb{N}$,

$$R(n_1, \dots, n_k) \iff \mathcal{N} \models \psi(t_{n_1}, \dots, t_{n_k}).$$

## Remarks

The source's claims beyond the statement above. The Open Logic Text defines the standard model $\mathfrak{N}$ in $\mathcal{L}_A$ (Definition 33.2, pp. 527–528), gives the definition $x < y \leftrightarrow \exists z\, (z' + x = y)$ as axiom $Q_8$ of Robinson's arithmetic (Definition 33.5, p. 528), remarks that $<$ can be defined in terms of the remaining symbols of $\mathcal{L}_A$ over $\mathfrak{N}$ and that $+$ can further be defined in terms of $\times$ and ${}'$ (Section 36.10, p. 583), and states that every $\mathcal{L}$-sentence has the same truth value in a structure and its reduct (Definition 25.1 and Proposition 25.2, p. 387). Halbeisen and Krapf use the defining equivalence $x < y \leftrightarrow \exists z\,(x + z' = y)$ as the leading example for eliminating a defined relation symbol (Chapter 6, p. 69). Van den Dries states the general preservation of $0$-definability under $0$-definitions of one structure in another (Section 4.5, Proposition 4.5.3, pp. 72–73). The page identifies the binary multiplication symbol $\times$ of $\mathcal{L}_A$ with $\cdot$ of $\mathcal{L}_{\mathrm{ring}}$ and reads $\bot$, $\wedge$, $\vee$ and $\exists$ as standard abbreviations in $\{\neg, \to, \forall\}$.

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Proof depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Soundness for theories](../../../first-order-logic/first-order-natural-deduction/models.md)
- [Extension by definition of a function symbol preserves provability and definability](extension-by-defined-function-symbol.md)
- [Extension by definition of a relation symbol preserves provability and definability](extension-by-defined-relation-symbol.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), <https://builds.openlogicproject.org/open-logic-complete.pdf>, CC BY 4.0: Section 25.1, Definition 25.1 and Proposition 25.2, p. 387 (reducts and expansions); Section 33.2, Definition 33.2 and Definition 33.5 (axiom $Q_8$), pp. 527–528; Section 36.10, p. 583.
- Lorenz Halbeisen and Regula Krapf, *Gödel's Theorems and Zermelo's Axioms: A Firm Foundation of Mathematics*, Birkhäuser, Basel, 2020 (not read; unverified); read in Lorenz Halbeisen's ETH Zürich lecture notes, Chapter 6 (file dated 2019-10-29), <https://people.math.ethz.ch/~halorenz/4students/LogikGT/Ch06.pdf>: example defining $<$ on p. 69, Theorem 6.1 (pp. 69–71) and Theorem 6.2 (pp. 71–73).
- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 4.5, Proposition 4.5.2 and remark, p. 71, and Proposition 4.5.3, pp. 72–73.
