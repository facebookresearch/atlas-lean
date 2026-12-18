# Relations definable in the standard model of arithmetic are represented in true arithmetic

Let $\mathcal{L}_A$ be the language of arithmetic (constant symbol $0$, unary function symbol ${}'$, binary function symbols $+$ and $\times$, and binary relation symbol $<$, with equality), let $\mathfrak{N} = (\mathbb{N}, 0, {}', +, \times, <)$ be the standard model of arithmetic with numerals $\overline{n} = 0'\cdots'$ ($n$ tick marks), as on [Computable relations are definable in the standard model of arithmetic](computable-relations-are-definable-in-the-standard-model.md), and let $\mathbf{TA} = \operatorname{Th}(\mathfrak{N}) = \{\varphi : \mathfrak{N} \models \varphi\}$ be true arithmetic, the [complete theory](../../../first-order-logic/theory-of-structure.md) of $\mathfrak{N}$ in $\mathcal{L}_A$.

**Lemma.**

1. $\mathbf{TA}$ is [consistent](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) and deductively closed: for every $\mathcal{L}_A$-sentence $\varphi$, $\mathbf{TA}$ [proves](../../../first-order-logic/first-order-natural-deduction/provable.md) $\varphi$ if and only if $\mathfrak{N} \models \varphi$.
2. The sequence of closed $\mathcal{L}_A$-[terms](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $(\overline{n})_{n \in \mathbb{N}}$ is a [sequence of numerals](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/sequence-of-numerals-of-a-theory.md) of $\mathbf{TA}$: for all natural numbers $n \neq m$, $\mathbf{TA} \vdash \overline{n} \neq \overline{m}$.
3. For every $k \in \mathbb{N}$ and every relation $R \subseteq \mathbb{N}^k$, $R$ is definable in $\mathfrak{N}$ (there is an $\mathcal{L}_A$-formula $\varphi(x_1, \dots, x_k)$ with free variables among the distinct variables $x_1, \dots, x_k$ such that $R(n_1, \dots, n_k) \iff \mathfrak{N} \models \varphi(\overline{n}_1, \dots, \overline{n}_k)$ for all $n_1, \dots, n_k \in \mathbb{N}$) if and only if $R$ is [represented](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-in-a-theory.md) in $\mathbf{TA}$ with respect to $(\overline{n})_{n \in \mathbb{N}}$.

## Remarks

The source's claims beyond the statement above. The Open Logic Text defines $\operatorname{Th}(\mathfrak{M})$ and proves it is complete for any structure $\mathfrak{M}$ (Section 25.5, Definition 25.11 and Proposition 25.12, p. 390), defines true arithmetic $\mathbf{TA}$ in $\mathcal{L}_A$ and notes it is consistent and closed under entailment (Section 33.2, Definition 33.3, p. 528, and Section 33.4, p. 534), and states immediately after Definition 37.11 that a relation is definable in $\mathfrak{N}$ if and only if it is representable in $\mathbf{TA}$ (Section 37.9, p. 597). Van den Dries similarly records that $\operatorname{Th}(\mathcal{A})$ is a complete theory closed under provability for every structure $\mathcal{A}$ (Section 5.5, Example (2), p. 93). Clause 2 links the standard numerals $\overline{n}$ (The Open Logic Text, Section 35.1, p. 556) to Jeřábek's definition of a sequence of numerals of a theory (Section 2.2, Definition 2.2, pp. 6–7).

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Sequence of numerals of a theory](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/sequence-of-numerals-of-a-theory.md)
- [Predicate represented in a theory](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-in-a-theory.md)

## Proof depends on

- [Soundness for theories](../../../first-order-logic/first-order-natural-deduction/models.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), <https://builds.openlogicproject.org/open-logic-complete.pdf>, CC BY 4.0: Section 25.5, Definition 25.11 and Proposition 25.12, p. 390; Section 33.2, Definition 33.2 and Definition 33.3, pp. 527–528; Section 33.4, p. 534; Section 35.1, p. 556; Section 37.9, Definition 37.11 and the remark immediately following it, p. 597.
- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 5.5, Example (2), p. 93.
- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026 (not read; unverified); read as arXiv:1710.09864v2 (23 July 2019), <https://arxiv.org/abs/1710.09864v2>: Section 2.2, Definition 2.2, pp. 6–7.
