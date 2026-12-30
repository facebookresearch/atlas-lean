# The isomorphism problem is undecidable for word-hyperbolic semigroups

No algorithm decides whether two word-hyperbolic semigroups, given by interpreted word-hyperbolic structures, are isomorphic, although each of them has word problem solvable in polynomial time.

A semigroup $S$ is word-hyperbolic in the sense of Duncan and Gilman if there are a finite generating set $A$ and a regular language $L \subseteq A^+$ mapping onto $S$ such that the language $\{u \#_1 v \#_2 w^{\mathrm{rev}} : u, v, w \in L,\ uv = w \text{ in } S\}$ is context-free; the source requires the interpretation $A^+ \to S$ to be injective on the alphabet $A$ (Definition 3.7), so that the structure determines $S$ up to isomorphism, and an interpreted word-hyperbolic structure is such a structure (finite automaton for $L$, context-free grammar for the multiplication language) together with an assignment of generators, a map $A \to L$ sending each letter to a word of $L$ representing the same element (Definitions 3.10 and 3.12). The isomorphism problem is undecidable for word-hyperbolic semigroups: no algorithm takes two interpreted word-hyperbolic structures and decides whether the semigroups they define are isomorphic (Theorem 5.5 of the source).

The same encoding shows that no algorithm takes an interpreted word-hyperbolic structure and decides whether the semigroup is automatic (respectively asynchronously automatic, biautomatic, asynchronously biautomatic) (Theorem 5.6). By contrast, the isomorphism problem is solvable for hyperbolic groups. Theorem 7.1 of the source is printed as a polynomial-time algorithm for the uniform word problem, polynomial in the lengths of the words and the size of the grammar; the bound its proof gives (Lemma 7.2) is $O(n^{5 + 5 \log(c+1)} \log n)$ in the total length $n$ of the input words, where the constant $c$ of Lemma 6.1 depends on the structure, so the algorithm decides the word problem, for each fixed structure, in time polynomial in the lengths of the words, and the source leaves open whether an exponent independent of the structure exists (the remark after Lemma 7.2).

## Depends on

- [Multiplication-preserving maps and group homomorphisms](../group-homomorphism.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Context-free languages](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for bijections preserving a binary operation.
- [Nonempty words as head and tail](../free-magmas-and-free-semigroups/nonempty-words-as-head-and-tail.md), for the free semigroup $A^+$.
- [Kleene's theorem](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md), for the finite automaton definition of regularity.
- [Encoded context-free grammars](../../../TheoryOfComputation/decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md), for the finite description of the multiplication language.
- [Regular relations](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/regular-and-automatic-relations/regular-relations.md), for synchronous recognition of padded pairs of words.
- [Rational relations and transducers](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md), for asynchronous recognition of pairs of words.
- [Polynomial-time computability under given encodings](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md), for time measured in the length of the input.
- [Word-hyperbolic groups](../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md), for hyperbolicity of the word metric on a group.

## Proof depends on

- [Universality of context-free grammars reduces from the Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/universality-problem-for-context-free-grammars/many-one-reducible-not-pcp-univ.md)
- [Whether a context-free grammar generates every word is undecidable](../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-univ.md)
- [Regularity of context-free languages is undecidable](../../../TheoryOfComputation/undecidable-problems/regularity-problem-for-context-free-languages/exists-not-tm2-decidable-is-regular.md)

## Expansion

- **Uniqueness up to isomorphism** of the semigroup determined by a word-hyperbolic structure with an interpretation injective on $A$.
- **Isomorphism criterion for the encoding of Lemma 5.4.** A computable map from context-free grammars $\Gamma$ over a finite alphabet $B$ to pairs of interpreted word-hyperbolic structures whose semigroups are isomorphic if and only if $L(\Gamma) = B^*$.
- **Automaticity criteria for the same encoding.** An interpreted word-hyperbolic structure computable from $\Gamma$ such that each of the four automaticity properties of its semigroup is separately equivalent to regularity of $L(\Gamma)$.
- **Word-problem time bound** of Lemma 7.2 for a fixed interpreted structure, with $c$ depending on that structure.

## Sources

- A. J. Cain and M. Pfeiffer, "Decision problems for word-hyperbolic semigroups", Journal of Algebra 465 (2016), 287–321, https://doi.org/10.1016/j.jalgebra.2016.07.007; read in arXiv:1303.1763v2 (Definitions 3.7, 3.10 and 3.12, Theorems 5.1, 5.2, 5.5, 5.6 and 7.1, Lemmas 5.4 and 7.2 and the remark after Lemma 7.2, of arXiv:1303.1763v2).
- J. E. Hopcroft and J. D. Ullman, for the undecidability of universality and of regularity for context-free languages, as quoted in Theorems 5.1 and 5.2 of arXiv:1303.1763v2 (not read; unverified).
