# Intuitionistic type theory

This node covers intuitionistic (Martin-Löf) type theory, a formal system and foundation for
constructive mathematics. Its judgments assert that a type is well formed, that a term has a type, and
that two types or two terms are equal; its type formers include dependent products $\Pi$, dependent
sums $\Sigma$ and identity types $\mathrm{I}(A, a, b)$ for terms $a,b$ of a type $A$, so that types
may depend on terms, and it is extended by inductive (and inductive-recursive) definitions and by
universes.

Its models include the groupoid model, which validates universe extensionality, a first step towards
Voevodsky's univalence axiom, and the model of the intensional theory in Kan simplicial sets, which
satisfies the univalence axiom: for types $A,B$ in a universe $\mathrm{U}$, the map
$\mathrm{I}(\mathrm{U}, A, B) \to (A \simeq B)$ associated with the identity eliminator is an equivalence.
Here $A \simeq B$ denotes the type of equivalences from $A$ to $B$.

For the syntax and rules, the [intensional presentation](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)
fixes cumulative universes and the choice of judgmental equality. Its elementary rules cover
[dependent functions](dependent-functions-and-application.md), [dependent pairs](dependent-pairs-and-projections.md)
and [identity types](identity-types-and-reflexivity.md); [based path induction](based-path-induction.md)
and [transport](transport-in-a-type-family.md) are derived constructions. These rules are only a fragment:
they do not establish normalization or describe models of the full theory.

## Depends on

- [Dependent functions and application](dependent-functions-and-application.md)
- [Dependent pairs and projections](dependent-pairs-and-projections.md)
- [Identity types and reflexivity](identity-types-and-reflexivity.md)
- [Based path induction](based-path-induction.md)
- [Transport in a type family](transport-in-a-type-family.md)
- [Groupoid](../../CategoryTheory/examples-of-categories/groupoids-and-connected-categories/groupoid.md)
- [Simplicial set](../../Topology/simplicial-homotopy-theory/simplicial-set.md)
- [Kan complex](../../Topology/simplicial-homotopy-theory/kan-complex.md)

## Proof depends on

None.

## Expansion

The following results need separate statements for the intensional fragment above:

- Propositions as types for the fragment of intuitionistic natural deduction with implication,
  conjunction and the two first-order quantifiers: preservation of derivability as inhabitation
  in the translated context, with universal and existential quantification interpreted by
  dependent products and dependent sums respectively.
- Existence, for every well-typed term (including a type) in any well-formed context, of a normal
  form under the computation rules for dependent functions, dependent pairs and identity types,
  including reductions under binders.
- Decidability of the typing judgment for a given well-formed context, a type in it and a fully
  annotated term with explicit universe levels.

Normalization and type checking each need a source for those exact rules. Extensions require
separate rules for the admitted inductive and inductive-recursive definitions.

The model results need separate statements specifying the universes and type formers interpreted:

- Soundness of the groupoid interpretation, universe extensionality for its universe of sets,
  and failure of uniqueness of identity proofs: two inhabitants of the same identity type with
  no identity between them.
- Soundness of the interpretation in Kan simplicial sets and univalence of its universe:
  the canonical map above is an equivalence for every pair of types in that universe.

## Sources

- P. Dybjer and E. Palmgren, *Intuitionistic type theory*, Stanford Encyclopedia of Philosophy,
  substantive revision 23 September 2024, §2, §3.2, §4 and §6.5. <https://plato.stanford.edu/entries/type-theory-intuitionistic/>
