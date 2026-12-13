# The bimodal logic of a Thue process is decidable exactly when its word problem is

Let $\mathfrak T$ be a Thue process over $A = \{w, b\}$ and $\Lambda(\mathfrak T)$ [its bimodal logic](bimodal-logic-of-a-thue-process.md). Then $\Lambda(\mathfrak T)$ is decidable if and only if $\mathfrak T$ has a decidable word problem.

Here $\Lambda(\mathfrak T)$ is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and $\mathfrak T$ has a *decidable word problem* when the set of codes of the pairs $(u, v) \in A^* \times A^*$ with $u = v$ in the monoid presented by $\mathfrak T$ is decidable in the same sense ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md), [the word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)). The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas and words over $A$ are coded by natural numbers through codings computable in both directions: the code of an object is computable from the object, and from a number one can compute whether it is a code and, if it is, the object it codes.

## Remarks

The source states: "Proposition 57 (Grefe) $\Lambda(\mathfrak T) = \mathsf{Th}\,\mathfrak{Sgr}(\mathfrak T) = \mathsf{Th}\,\langle\mathfrak{Sgr}(\mathfrak T), [\epsilon]\rangle$. $\Lambda(\mathfrak T)$ is decidable iff $\mathfrak T$ is decidable. $\Lambda(\mathfrak T)$ is tabular iff $\mathfrak T$ presents a finite semigroup." (Kracht and Wolter, p. 42). The page states the second claim; the first is [the logic of the frame](logic-of-a-thue-process-is-the-logic-of-its-frame.md). After proving the first claim the source's proof states: "It follows that if $\mathfrak T$ is undecidable, so is $\Lambda(\mathfrak T)$. And if $\mathfrak T$ is decidable, so is $\Lambda(\mathfrak T)$." (p. 42).

The source states: "The word problem of $\mathfrak T$ is the problem to decide whether in the semigroup presented by $\mathfrak T$ the equation $\vec x \approx \vec y$ holds for arbitrary given $\vec x, \vec y \in A^*$." (p. 40), and "Let us note that the above theorem would be false if $A$ had only one symbol. In that case, every Thue process is decidable." (p. 40).

The page adds the reading of "$\mathfrak T$ is decidable" as "$\mathfrak T$ has a decidable word problem", and the assumptions on the variables and the codings.

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [The word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The bimodal logic of a Thue process is the logic of its frame](logic-of-a-thue-process-is-the-logic-of-its-frame.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, p. 40 (the word problem of a Thue process), and Proposition 57 and its proof, p. 42. The source credits the proposition to C. Grefe, *Modale Logiken funktionaler Frames*, Master's thesis, FU Berlin, 1994 (its reference [15]), which was not read.
