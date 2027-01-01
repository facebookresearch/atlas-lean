# Fixed-point logic with counting does not capture PTIME

There is a Boolean query on graphs of maximum degree $3$, the query of Cai, Fürer and Immerman, that is decidable in polynomial time but is not definable in fixed-point logic with counting, FP+C. Consequently FP+C does not [capture PTIME](logics-capturing-ptime.md), and it does not capture PTIME on the class of graphs of maximum degree $3$.

Here FP+C is inflationary fixed-point logic extended by counting, in the formal definition that Grohe's note credits to Grädel and Otto.

## Depends on

- [Logics capturing PTIME on a class of structures](logics-capturing-ptime.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)
- [Subcubic graphs](../../complexity-classes/weisfeiler-leman-complexity/subcubic-graphs.md)
- [Inflationary fixed points with a counting sort](inflationary-fixed-points-with-a-counting-sort.md)
- [Consistent choices in cubic parity graphs](consistent-choices-in-cubic-parity-graphs.md)

## Proof depends on

- [Reading cubic parity from six-cycles](reading-cubic-parity-from-six-cycles.md)
- [Bounded pebbles for a fixed counting sentence](bounded-pebbles-for-a-fixed-counting-sentence.md)
- [Moving one crossing on a grid of squares](moving-one-crossing-on-a-grid-of-squares.md)

## Expansion

Compare the explicit two-sorted syntax and uncoloured parity variant with the conventions and query in Grohe’s account. For this presentation the parity test gives a polynomial-time query on all graphs, rejecting malformed inputs. For any proposed sentence choose its pebble bound and use the two cubic graphs at that bound. They already contradict agreement on the degree-three class.

## Sources

- M. Grohe, *The Quest for a Logic Capturing PTIME*, *Proceedings of the 23rd Annual IEEE Symposium on Logic in Computer Science (LICS 2008)*, IEEE, 2008, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>, the section on fixed-point logic with counting (the query is decidable in polynomial time and not definable in FP+C, so FP+C does not capture PTIME on the class of all graphs; the formal definition of FP+C is credited to Grädel and Otto) and Problem 1 with its remarks (the query is a query on graphs of degree $3$). Grohe credits the query and its properties to J. Cai, M. Fürer and N. Immerman, *An optimal lower bound on the number of variables for graph identification*, *Combinatorica* 12 (1992), 389–410 (not read; unverified).
