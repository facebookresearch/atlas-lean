# Fixed-point logic with counting does not capture PTIME

There is a Boolean query on graphs of maximum degree $3$, the query of Cai, Fürer and Immerman, that is decidable in polynomial time but is not definable in fixed-point logic with counting, FP+C. Consequently FP+C does not [capture PTIME](logics-capturing-ptime.md), and it does not capture PTIME on the class of graphs of maximum degree $3$.

Here FP+C is inflationary fixed-point logic extended by counting, in the formal definition that Grohe's note credits to Grädel and Otto.

## Depends on

- [Logics capturing PTIME on a class of structures](logics-capturing-ptime.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)
- Fixed-point logic with counting FP+C and the query of Cai, Fürer and Immerman (no pages yet).

## Expansion

Add a page defining FP+C as a logic in the sense above and a page defining the query of Cai, Fürer and Immerman on graphs of maximum degree $3$. Then separate the polynomial-time decision procedure for the query from the proof that no FP+C sentence defines it.

## Sources

- M. Grohe, *The Quest for a Logic Capturing PTIME*, *Proceedings of the 23rd Annual IEEE Symposium on Logic in Computer Science (LICS 2008)*, IEEE, 2008, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>, the section on fixed-point logic with counting (the query is decidable in polynomial time and not definable in FP+C, so FP+C does not capture PTIME on the class of all graphs; the formal definition of FP+C is credited to Grädel and Otto) and Problem 1 with its remarks (the query is a query on graphs of degree $3$). Grohe credits the query and its properties to J. Cai, M. Fürer and N. Immerman, *An optimal lower bound on the number of variables for graph identification*, *Combinatorica* 12 (1992), 389–410 (not read; unverified).
