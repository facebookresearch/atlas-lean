# Freeze LTL with quasi-ordered attributes

Freeze LTL with quasi-ordered attributes is a temporal logic on finite data words whose positions carry a letter and a data value for each attribute. A freeze quantifier $\downarrow^x$ stores the values of $x$ and of every attribute below it, and a check $\uparrow^x$ compares them with the current position.

The [formula grammar](formula.md) has two register operations: freeze stores a [partial valuation](partial-valuation.md), and check compares restrictions by [equivalence](equivalent.md). See [satisfaction at a position](satisfies-at.md) for the evaluation rules, [sentences](is-sentence.md) for guarded checks, [word satisfaction](satisfies.md) and [satisfiability](satisfiable.md) for the two model predicates, and [tree-quasi-orderings](is-tree-quasi-order.md) for the condition on attributes.

In Decker and Thoma’s satisfiability problem the alphabet and the preordered set of attributes are finite, the data domain is infinite, and words are finite and nonempty.

## Sources

- N. Decker and D. Thoma, "On freeze LTL with ordered attributes", in *Foundations of Software Science and Computation Structures (FoSSaCS 2016)*, Lecture Notes in Computer Science 9634, Springer, 2016, pp. 269–284, doi:10.1007/978-3-662-49630-5_16; read as arXiv:1504.06355v2 (extended version), <https://arxiv.org/abs/1504.06355v2>: the section "Semantics and Undecidability of LTL↓qo" (attributed data words, restrictions to downward closures, the equivalence of partial valuations, the semantics, and tree-quasi-orderings).
