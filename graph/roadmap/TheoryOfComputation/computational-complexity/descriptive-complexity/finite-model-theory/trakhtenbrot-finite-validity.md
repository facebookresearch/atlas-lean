# Trakhtenbrot's theorem on finite satisfiability

Over any vocabulary with at least one binary relation symbol, no algorithm decides which first-order sentences have a finite model; the finitely valid sentences are not recursively enumerable, so first-order logic has no complete proof system for finite structures.

**Theorem (Trakhtenbrot, 1950).** Let $\sigma$ be a finite relational vocabulary containing at least one binary relation symbol. The set $\mathrm{FinSat}(\sigma)$ of first-order $\sigma$-sentences that have a finite model (a model whose universe is a nonempty finite set) is recursively enumerable but not decidable; it is $\Sigma^0_1$-complete. Consequently the set $\mathrm{FinVal}(\sigma)$ of sentences true in every finite $\sigma$-structure is $\Pi^0_1$-complete, hence not recursively enumerable. The same holds over vocabularies with a function symbol of arity at least two, and already over vocabularies with [two unary function symbols](../../../../Logic/first-order-logic/undecidable-prefix-classes/finite-satisfiability-with-one-universal-quantifier-and-two-unary-functions.md). It fails for purely relational vocabularies in which all relation symbols are unary, where finite satisfiability is decidable.

## Expansion

The proof reduces the halting problem for deterministic Turing machines started on the empty tape: from a machine $M$ one writes a sentence $\varphi_M$ over a vocabulary with a linear order, a successor, and predicates for tape contents, head position and states, whose finite models are exactly encodings of halting runs of $M$; a binary relation then simulates the auxiliary symbols by standard interpretations. Recursive enumerability of finite satisfiability follows by enumerating finite structures, so the reduction yields $\Sigma^0_1$-completeness and, by negation, $\Pi^0_1$-completeness of finite validity.

Key unstated prerequisites needed before this node is ready for formalization:

- Encoding of a halting computation of a Turing machine as a finite ordered structure and the first-order sentence axiomatizing such encodings
- Interpretation of an arbitrary finite relational vocabulary in a single binary relation preserving finite satisfiability

## Depends on

None.

## Proof depends on

- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer (2004), [doi:10.1007/978-3-662-07003-1](https://doi.org/10.1007/978-3-662-07003-1) (Chapter 9, Trakhtenbrot's theorem).
- B. A. Trakhtenbrot, "Impossibility of an algorithm for the decision problem in finite classes", Doklady Akademii Nauk SSSR 70 (1950), 569–572 (main theorem).
