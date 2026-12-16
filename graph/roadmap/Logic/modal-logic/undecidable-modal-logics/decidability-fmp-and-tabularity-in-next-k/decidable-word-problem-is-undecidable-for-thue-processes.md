# Having a decidable word problem is undecidable for Thue processes over two letters

No algorithm decides, given a Thue process $\mathfrak T$ over the two-letter alphabet $A = \{w, b\}$, whether $\mathfrak T$ has a decidable word problem: the set of codes of the Thue processes over $A$ with a decidable word problem is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here a Thue process over $A$ is a finite set of equations $u \approx v$ with $u, v \in A^*$, the words over $A$ with the empty word included, that is, a finite monoid presentation over $A$ ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)). It has a *decidable word problem* when the set of codes of the pairs $(u, v) \in A^* \times A^*$ with $u = v$ in the monoid presented by $\mathfrak T$ is decidable by a multi-stack machine ([the word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)). The page assumes that words over $A$ and Thue processes over $A$ are coded by natural numbers through codings computable in both directions: the code of an object is computable from the object, and from a number one can compute whether it is a code and, if it is, the object it codes.

## Remarks

The source's claims beyond the statement above. Kracht and Wolter present Theorem 55 as a list of known results on Thue processes over a two-letter alphabet; the page's statement is its item 2, credited to Markov [21]. The other items say that some Thue process over such an alphabet has an undecidable word problem (item 1, credited to [22]), and that no algorithm decides whether two such processes present the same semigroup (item 3), whether one is trivial, that is, presents the semigroup with one element (item 4, credited to Rabin [23]), or whether one presents a finite semigroup (item 5) (§12, p. 40). Items 4 and 5 are [triviality](triviality-is-undecidable-for-thue-processes.md) and [finiteness](finiteness-is-undecidable-for-thue-processes.md). The source remarks that item 1 follows from item 2 and item 3 from item 4, and that the theorem would fail over a one-letter alphabet, where each Thue process is decidable (p. 40). The page adds the reading of a Thue process as a finite monoid presentation and the assumptions on the codings.

## Depends on

- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [The word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source recalls item 2 among results it calls known, citing Markov [21] without proof, and derives item 1 from it in one sentence. A good expansion links a settled proof that having a decidable word problem is undecidable for finite monoid presentations over two letters, and the step from presentations over an arbitrary finite alphabet to presentations over two letters, which no source read here gives. Leads: A. A. Markov, *Impossibility of certain algorithms in the theory of associative systems* (Russian), *Doklady Akademii Nauk SSSR* 77, 953–956 (1951), the source's [21], not read; monographs on string rewriting or on decision problems for semigroups; and, for groups, [the Adian–Rabin theorem](../../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/adian-rabin-theorem.md) and [the undecidability of solvability of the word problem for finite presentations](../../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/standard-properties-of-finite-presentations-undecidable.md), which concern group presentations.

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Theorem 55(2) and the remarks after it, p. 40.
- A. A. Markov, "Impossibility of certain algorithms in the theory of associative systems" (Russian), *Doklady Akademii Nauk SSSR* 77, 953–956 (1951), the source's reference [21] for item 2 (original source, cited beside the copy read; not read).
