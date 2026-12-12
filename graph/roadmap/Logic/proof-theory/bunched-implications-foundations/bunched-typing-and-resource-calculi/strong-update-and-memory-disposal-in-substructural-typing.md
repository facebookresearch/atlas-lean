# Strong update and memory disposal in substructural typing

Substructural and bunched type systems with linear location capabilities decouple *pointer identity* (which may be freely aliased in an additive context) from *ownership capability* (which is tracked multiplicatively), enabling type-safe *strong update*, explicit *memory disposal*, and *state encapsulation*.

For each abstract location $\rho$, the type system distinguishes an unrestricted pointer type $\mathrm{ptr}(\rho)$ from a linear capability type $\mathrm{Cap}(\rho, A)$ witnessing exclusive ownership of the cell $\rho$ currently holding a value of type $A$. Core memory operations have substructural signatures:

- **Allocation**: $\mathrm{new}\, v$ consumes $v : A$ and produces $\exists \rho.\, (\mathrm{Cap}(\rho, A) \ast !\mathrm{ptr}(\rho))$.
- **Strong update**: $\mathrm{swap}\, (\mathrm{Cap}(\rho, A), \mathrm{ptr}(\rho), w)$ with $w : B$ returns $(\mathrm{Cap}(\rho, B) \ast A)$, changing the cell's stored type from $A$ to $B$ without invalidating aliased copies of $\mathrm{ptr}(\rho)$.
- **Disposal**: $\mathrm{free}\, (\mathrm{Cap}(\rho, A), \mathrm{ptr}(\rho))$ consumes the unique capability $\mathrm{Cap}(\rho, A)$ and returns $A$, statically preventing any subsequent dereference or double free.

Because capabilities cannot be duplicated, well-typed programs preserve store typing and never dereference a disposed location even when aliases to $\mathrm{ptr}(\rho)$ remain in scope.

## Depends on

- [Bunched lambda-calculus and typing](bunched-lambda-calculus-and-typing.md)

## Proof depends on

None.

## Sources

- A. Ahmed, M. Fluet and G. Morrisett, "L³: A Linear Language with Locations", *Fundamenta Informaticae* 77(4), 2007, pp. 397–449, [ACM Digital Library](https://dl.acm.org/doi/10.5555/1370435.1370439).
- M. Hofmann, "A Type System for Bounded Space and Functional In-Place Update", *Nordic Journal of Computing* 7(4), 2000, pp. 258–289; preliminary version in ESOP 2000, [DOI 10.1007/3-540-46425-5_11](https://doi.org/10.1007/3-540-46425-5_11).
