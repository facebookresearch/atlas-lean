# Janiczak's theory of an equivalence relation

Let $L_E$ be the first-order language with equality and a single binary relation symbol $E$. *Janiczak's theory* $\mathsf{Jan}$ (in Visser's formulation) is the recursively enumerable theory in $L_E$ (under classical first-order [provability](../../../../../first-order-logic/first-order-natural-deduction/provable.md)) axiomatized by the following sentences:

- **J1.** $E$ is an equivalence relation:

    $$\forall x\, E(x, x), \qquad \forall x\, \forall y\, (E(x, y) \to E(y, x)), \qquad \forall x\, \forall y\, \forall z\, ((E(x, y) \wedge E(y, z)) \to E(x, z)).$$

- **J2.** For every integer $n \ge 1$, there is at most one $E$-equivalence class of cardinality exactly $n$.
- **J3.** For every integer $n \ge 1$, there are at least $n$ distinct $E$-equivalence classes each having at least $n$ elements.

For each natural number $n \in \mathbb{N}$, define the $L_E$-sentence $\mathsf{A}_n$ to assert that there exists an $E$-equivalence class of cardinality exactly $n + 1$:

$$\mathsf{A}_n := \exists x_0 \dots \exists x_n\, \biggl(\bigwedge_{0 \le i < j \le n} x_i \neq x_j \wedge \bigwedge_{0 \le i \le n} E(x_0, x_i) \wedge \forall y\, \biggl(E(x_0, y) \to \bigvee_{0 \le i \le n} y = x_i\biggr)\biggr).$$

The schemas J2 and J3 are indexed by positive integers $n \ge 1$ (equivalence classes are nonempty).

## Remarks

The source's claims beyond the statement above. Visser notes in Section 2.3, footnote 4 (p. 537), that $\mathsf{Jan}$ differs slightly from the theory considered by A. Janiczak (1953) (not read; unverified) by adding axiom schema J3 so as to make the Boolean-combination characterization of Theorem 7 as simple as possible.

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.3, p. 537 and footnote 4.
- A. Janiczak, "Undecidability of some simple formalized theories", *Fundamenta Mathematicae* 40:131–139, 1953 (not read; unverified); cited through Visser (2024), Section 2.3, p. 537.
