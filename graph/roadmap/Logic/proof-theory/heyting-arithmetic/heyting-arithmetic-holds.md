# Heyting Arithmetic (claim)

Heyting arithmetic is first-order arithmetic with intuitionistic natural deduction and
equality, Peano axioms, induction for every formula (with parameters), and the defining equations
of primitive recursive function symbols. Its expansion by these symbols is conservative over
arithmetic without them: an arithmetic sentence is derivable in the expansion exactly when it is
derivable in the base theory. The expansion has one function symbol for each primitive
recursive presentation (`PRCode`), so different presentations of the same function are different
symbols; `PRCode.primitive_recursive` and `PRCode.represents` show that the presentations compute
exactly the primitive recursive functions (`Nat.Primrec'`). `baseHATheory` reuses
`Arithmetic.PATheory` and supplies induction and the predecessor axiom with genuine
intuitionistic connectives.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, University of Copenhagen lecture notes, May 1998, §11.4 (definition of HA). The source does not prove the conservativity of the expansion.
