# Segerberg derivability for PDL

On the PDL syntax with primitive box, implication and falsity, write $\vdash_S \varphi$ for
membership in the least set of formulas containing every instance of a classical propositional
tautology schema, obtained by substituting PDL formulas for its propositional variables, and
the following schemas:

- $[\alpha](\varphi \to \psi) \to ([\alpha]\varphi \to [\alpha]\psi)$;
- $[\alpha](\varphi \wedge \psi) \leftrightarrow ([\alpha]\varphi \wedge [\alpha]\psi)$;
- $[\alpha \cup \beta]\varphi \leftrightarrow ([\alpha]\varphi \wedge [\beta]\varphi)$;
- $[\alpha;\beta]\varphi \leftrightarrow [\alpha][\beta]\varphi$;
- $[\psi?]\varphi \leftrightarrow (\psi \to \varphi)$;
- $[\alpha^*]\varphi \leftrightarrow (\varphi \wedge [\alpha][\alpha^*]\varphi)$;
- $(\varphi \wedge [\alpha^*](\varphi \to [\alpha]\varphi)) \to [\alpha^*]\varphi$.

The set is closed under modus ponens (from $\varphi$ and $\varphi \to \psi$, infer $\psi$)
and generalization (from $\varphi$, infer $[\alpha]\varphi$). Here $\alpha,\beta$ range over
all programs and $\varphi,\psi$ over all formulas; Boolean connectives other than implication
and falsity are classical abbreviations. Generalization is a rule of theoremhood, not a rule
for an assumption true only at the current world.

## Remarks

Cornell CS 6861 Handout B, §2, pp. 4–5, states these axioms with $\langle\alpha\rangle$ primitive and
$[\alpha]\varphi$ as $\neg\langle\alpha\rangle\neg\varphi$:
$\langle\alpha\rangle\varphi \wedge [\alpha]\psi \to \langle\alpha\rangle(\varphi \wedge \psi)$,
$\langle\alpha\rangle(\varphi \vee \psi) \leftrightarrow \langle\alpha\rangle\varphi \vee \langle\alpha\rangle\psi$,
$\langle\alpha \cup \beta\rangle\varphi \leftrightarrow \langle\alpha\rangle\varphi \vee \langle\beta\rangle\varphi$,
$\langle\alpha;\beta\rangle\varphi \leftrightarrow \langle\alpha\rangle\langle\beta\rangle\varphi$,
$\langle\psi?\rangle\varphi \leftrightarrow \psi \wedge \varphi$,
$\varphi \vee \langle\alpha\rangle\langle\alpha^*\rangle\varphi \to \langle\alpha^*\rangle\varphi$ and
$\langle\alpha^*\rangle\varphi \to \varphi \vee \langle\alpha^*\rangle(\neg\varphi \wedge \langle\alpha\rangle\varphi)$,
with the same two rules. Its Theorem 3(ii)–(viii) and (xiii), p. 5, derives the schemata above
in that system, and p. 6 calls Theorem 3(ii)–(viii) the modal duals of those axioms.

## Depends on

- [PDL formulas](propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](propositional-dynamic-logic-pdl/program.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, [*Dynamic Logic*](https://direct.mit.edu/books/book/1973/chapter/53894/Propositional-Dynamic-Logic), MIT Press, 2000, Axiom System 5.5, pp. 173–174.
- Cornell CS 6861, [Handout B, *Propositional Dynamic Logic*](https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf), April 6, 2024, §2, pp. 4–5 (diamond presentation), and Theorem 3(ii)–(viii), (xiii), p. 5, with the discussion of modal duals on p. 6.
