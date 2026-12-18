# Every formula provable in Heyting arithmetic is realizable

Let $\varphi$ be a formula of the language of [Heyting arithmetic](heyting-arithmetic.md). If $\mathrm{HA} \vdash \varphi$, then $\varphi$ is [realizable](kleene-realizability.md): if $\varphi$ is closed, some natural number realizes $\varphi$; if the free variables of $\varphi$ are the distinct variables $x_1, \dots, x_k$ with $k \ge 1$, there is a total recursive function $f$ of $k$ arguments such that, for all $n_1, \dots, n_k \in \mathbb{N}$, the number $f(n_1, \dots, n_k)$ realizes the closed formula $\varphi(\underline{n_1}, \dots, \underline{n_k})$, where $\underline{n}$ is the [numeral](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md) of $n$.

## Remarks

Sørensen and Urzyczyn's Definition 11.5.1 defines realizability for closed formulas of the language of arithmetic (p. 176), and their Theorem 11.5.2 (p. 178) applies it to the formulas of HA, whose language has a function symbol for each primitive recursive function (Section 11.4, p. 174); the page reads a closed atomic formula of that language as true when it holds in $\mathbb{N}$ with each such symbol read as its function. The notes' numeral of $n$ is the term $1 + 1 + \dots + 1$ with $n$ copies of $1$ (Section 11.1, p. 169), in their signature with $1$ in place of a successor symbol; the page uses the numerals of [Numerals](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md), built from $0$ and $S$, as the Kleene realizability page does.

## Depends on

- [Heyting arithmetic](heyting-arithmetic.md)
- [Kleene realizability](kleene-realizability.md)
- [Numerals](../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)

## Proof depends on

- [Realizer of the axiom scheme A → B → A](realizer-of-the-first-implicational-axiom-scheme.md)
- [Realizer of the axiom scheme (A → B → C) → (A → B) → A → C](realizer-of-the-second-implicational-axiom-scheme.md)
- [Parametrized s-m-n theorem](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/exists-computable-code.md): indices of partial recursive functions computed from parameters, which the source obtains from Kleene's $S^m_n$ functions

## Expansion

The source proves the theorem by induction on derivations in a Hilbert-type formulation of HA, prints two of its cases, the two axiom schemes above, and refers to S. C. Kleene, *Introduction to Metamathematics* (1952), §82, for the rest (p. 178). This page becomes ready once:

- A Hilbert-type formulation of HA, with the propositional axiom schemes, the quantifier axioms, modus ponens and generalization of Section 9.3 (p. 148) and the axioms of arithmetic, and the theorem that it proves the same formulas as HA, whose natural deduction the [Heyting arithmetic](heyting-arithmetic.md) page defines (proof prerequisite; not yet stated). The notes list propositional axiom schemes for implication only (Section 5.3, p. 81, and Remark 5.3.7, p. 82) and state the equivalence of their Hilbert-style system with natural deduction for pure first-order logic without proof (Theorem 9.3.6, p. 149).
- The induction on derivations with the generalized induction hypothesis for formulas with free variables, which the notes mention and skip (proof prerequisite; not yet stated).
- Realizers for the other axiom schemes and rules: the propositional axioms for $\wedge$, $\vee$ and $\bot$, the quantifier axioms, modus ponens, generalization, the equality axioms $t = t$ and $s = t \wedge \varphi[s/x] \to \varphi[t/x]$, which the notes count among the axioms of Peano arithmetic (Section 11.2, p. 170), the other axioms of Peano arithmetic, among them the induction scheme, and the defining equations of the primitive recursive functions (proof prerequisites; not yet stated).
- Kleene's $S^m_n$ theorem with primitive recursive functions $S^m_n$, which the notes recall without proof (p. 177) and which gives primitive recursive functions as the two realizer pages assume them; the parametrized s-m-n theorem linked above gives a computable map instead (proof prerequisite; not yet stated).

Leads, none of them read for this page: Kleene, *Introduction to Metamathematics*, §82; D. Nelson, "Recursive functions and intuitionistic number theory", *Transactions of the American Mathematical Society* 61 (1947), pp. 307–368; A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I, North-Holland, 1988.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes whose preface is dated May 1998, with their page numbers: Section 11.5, pp. 176–178 (Definition 11.5.1 and the definition of a realizable formula after it, the notation for partial recursive functions, and Theorem 11.5.2 with its proof sketch); Section 11.4, p. 174 (the language of HA).
