# Strong update and memory disposal in substructural typing

The following schematic signatures for strong update and disposal separate a pointer, which may have aliases, from a linear capability used to access the cell.

For each abstract location $\rho$, the signatures distinguish an unrestricted pointer type $\mathrm{ptr}(\rho)$ from a linear capability type $\mathrm{Cap}(\rho, A)$ intended to represent exclusive ownership of the cell $\rho$ currently holding a value of type $A$. Core memory operations have substructural signatures:

- **Allocation**: $\mathrm{new}\, v$ consumes $v : A$ and produces $\exists \rho.\, (\mathrm{Cap}(\rho, A) \ast !\mathrm{ptr}(\rho))$.
- **Strong update**: $\mathrm{swap}\, (\mathrm{Cap}(\rho, A), \mathrm{ptr}(\rho), w)$ with $w : B$ returns $(\mathrm{Cap}(\rho, B) \ast A)$, changing the cell's stored type from $A$ to $B$.
- **Disposal**: $\mathrm{free}\, (\mathrm{Cap}(\rho, A), \mathrm{ptr}(\rho))$ consumes the unique capability $\mathrm{Cap}(\rho, A)$ and returns $A$.

These signatures alone give no store-safety theorem. Such a result needs an operational semantics that tracks where capabilities come from, requires fresh locations on allocation and proves that each step preserves the correspondence between capabilities and live cells of the stated types.

## Depends on

- [Bunched lambda-calculus and typing](bunched-lambda-calculus-and-typing.md)

## Proof depends on

None.

## Sources

- A. Ahmed, M. Fluet and G. Morrisett, "L³: A Linear Language with Locations", *Fundamenta Informaticae* 77(4), 2007, pp. 397–449, [ACM Digital Library](https://dl.acm.org/doi/10.5555/1370435.1370439).
- M. Hofmann, "A Type System for Bounded Space and Functional In-Place Update", *Nordic Journal of Computing* 7(4), 2000, pp. 258–289; preliminary version in ESOP 2000, [DOI 10.1007/3-540-46425-5_11](https://doi.org/10.1007/3-540-46425-5_11).
