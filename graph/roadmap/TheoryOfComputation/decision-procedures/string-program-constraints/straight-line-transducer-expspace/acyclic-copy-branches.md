# Each chosen copy branch is an acyclic conjunction

Selecting one boundary-state chain at each local disjunction produces a conjunction of regular tests and transducer atoms with an undirected forest of transducer atoms. Selection requires writing only that conjunction, not enumerating the disjunction.

Let $\psi$ be a straight-line constraint normalized to one positive regular test per variable, of explicit size $M$, with dimension $D$. Apply the assignment-preserving copy translation. Each branch retains all identity atoms, chooses one transducer state chain for each transduction, and one automaton state chain for each regular test. A branch is interpreted as a conjunction; the translated formula is satisfiable exactly when some branch is. All choices keep the start and final boundary conditions. If there is no choice for a test, no branch using that test exists.

The graph of binary atom occurrences has one edge for each transducer atom. Each edge runs from a copy of an earlier original variable to a copy of a later original variable, and each output copy has at most one incoming edge: an identity from its unique selector, a single factor of a selected transducer chain, or no defining atom if it is a source. In any undirected cycle a vertex latest in the order of original variables would have two incoming edges, counting parallel edges separately. Thus there are no cycles, parallel edges or self-loops.

For each original variable there are at most $D$ copies. Each selected membership test or transducer factor uses the same transition table as its original atom and replaces only endpoints; even storing each of these tables separately needs at most $D$ times their total written size, up to polynomial overhead for indices and labels. For a nonempty variable set the resulting size is at most $D\,\operatorname{poly}(M)$; the empty formula needs only constant space. There are at most $|Q|^{d_x+1}$ possible state sequences for an automaton with state set $Q$ on the copies of $x$, while a guessed sequence has only $d_x+1$ entries. The estimate applies to a chosen branch, not to a written enumeration of all choices.

## Depends on

- [The copy translation preserves assignments after reassembly](assignment-preserving-copy-translation.md)
- [Acyclic transducer constraints: decision and witness bounds](../acyclic-transducer-constraints-are-pspace-complete.md)

## Proof depends on

- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.1, Step 3 and Lemma 9, and Section 4.2.2 (size of the selected conjunction).
