# First-order rank types of strings form a finite aperiodic semigroup

For each rank, the first-order types of nonempty words are finitely many and form an aperiodic semigroup under concatenation.

For $r \in \{0, 1, \dots\}$ and a finite alphabet $\Sigma$, let $h_r$ map a string $w \in \Sigma^+$ to the rank $r$ type of the [ordered model](string-to-string-mso-interpretation.md) of $w$, that is, the set of first-order sentences of quantifier rank at most $r$ that $w$ satisfies. The image of $h_r$, the set of rank $r$ types of strings, is a finite [aperiodic](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md) semigroup whose product of two types is the type of the concatenation of strings of those types, and $h_r$ is a semigroup homomorphism from $\Sigma^+$ to it.

## Depends on

- [Aperiodic finite monoids](../../automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/aperiodic-finite-monoids.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Expansion

The source states this in one sentence of the proof of Lemma 11, citing the section on compositionality of first-order logic in L. Libkin, "Elements of finite model theory" (Springer, 2013, Section 3.4), and gives no argument for finiteness or aperiodicity. A good expansion has a page for rank $r$ types of strings with the semigroup structure that compositionality (Ehrenfeucht–Fraïssé games) provides, and one for the aperiodicity of that semigroup.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4.2, the proof of Lemma 11 (the paragraph defining $h$ as the map to rank $\omega$ types), and Section 4.1 for the definition of types.
