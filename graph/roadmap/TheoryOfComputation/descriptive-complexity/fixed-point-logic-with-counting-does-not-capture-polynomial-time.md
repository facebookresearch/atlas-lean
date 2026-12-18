# Fixed-point logic with counting does not capture polynomial time

Let $\mathrm{FP}+\mathrm{C}$ be fixed-point logic with counting, the logic introduced, somewhat informally, by Immerman and given its formal definition, based on inflationary fixed-point logic, by Grädel and Otto, as Grohe recounts.

**Theorem (Cai, Fürer and Immerman).** There is a Boolean query on finite graphs, the *CFI-query*, that is decidable in polynomial time but not definable in $\mathrm{FP}+\mathrm{C}$. Hence $\mathrm{FP}+\mathrm{C}$ does not [capture PTIME](logics-and-capturing-polynomial-time.md) on the class of all graphs. The CFI-query is actually a query on graphs of degree $3$, so $\mathrm{FP}+\mathrm{C}$ does not capture PTIME on the class of graphs of degree $3$.

## Depends on

- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)
- [Capturing polynomial time on a class of structures](capturing-polynomial-time-on-a-class-of-structures.md)
- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)

## Proof depends on

- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)

## Expansion

The page is not ready because the logic $\mathrm{FP}+\mathrm{C}$ is not defined on any page, the source note only citing its definition, and the CFI-query and the proof that it is not definable are in the cited paper of Cai, Fürer and Immerman. The expansion needs a page for $\mathrm{FP}+\mathrm{C}$ (inflationary fixed points with counting, after Grädel and Otto) and a page for the CFI graphs and the inexpressibility proof.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: section "Fixed-point logic with counting" (the history of $\mathrm{FP}+\mathrm{C}$, and the query of Cai, Fürer and Immerman, which is decidable in PTIME but not definable in $\mathrm{FP}+\mathrm{C}$) and the remark to Problem 1 ("It is known that FP+C does not capture PTIME on the class of graphs of degree 3, because the CFI-query is actually a query on graphs of degree 3"). The original is J.-Y. Cai, M. Fürer and N. Immerman, "An optimal lower bound on the number of variables for graph identification", *Combinatorica* 12:389–410, 1992.
