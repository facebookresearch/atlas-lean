# Voevodsky's general initiality conjecture for dependent type theories

For a general mathematical class of systems of inference rules defining dependent type theories (including univalent universes), is the syntactic term model constructed from well-typed raw syntax an initial object in the category of models of those rules?

In Voevodsky's framework for the semantics of [intuitionistic type theory](intuitionistic-type-theory.md) and related systems of [judgments and universes](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md), a type theory specified by raw syntax and a system $S$ of inference rules induces a *term C-system* (or equivalently a syntactic category with families, CwF) equipped with operations matching $S$. An *abstract model* is a C-system (or CwF) carrying the same system of operations, such as the simplicial-set model of univalent foundations. The *Initiality Conjecture* asserts that for every admissible system of inference rules $S$, the term model is initial in the category of $S$-models, so that every semantic model determines a unique structure-preserving interpretation of the syntax.

## Depends on


- [Intuitionistic type theory](intuitionistic-type-theory.md)
- [Context, typing, and equality judgments for intensional type theory](syntax-and-judgments-of-intensional-type-theory/intensional-type-theory-judgments-and-rules.md)
- [Raw sequents of dependent type theory](raw-sequents-of-dependent-type-theory.md)
- [Context identification by type equality](context-identification-by-type-equality.md)
- [Restricted two-sorted binding signature](restricted-two-sorted-binding-signature.md)

## Proof depends on

None.

## Expansion

A [restricted two-sorted binding signature](restricted-two-sorted-binding-signature.md) specifies the sorts and binding arities of raw constructors. The [raw-sequent encoding](raw-sequents-of-dependent-type-theory.md) gives the five sequent sets, and [context identification by type equality](context-identification-by-type-equality.md) specifies the relation used to form the object quotient when the relation is an equivalence. These ingredients do not construct a term C-system. The remaining components are:

- Separate definitions of C-systems (Cartmell’s contextual categories) and categories with families.
- The construction of the term C-system from raw syntax and the least rule-closed set of sequents, including the structural conditions that justify the subquotient, its substitution morphisms, and the operations interpreting the rules.
- Streicher’s initiality theorem for the Calculus of Constructions with decorated application.
- The concrete Martin-Löf initiality results of Menno de Boer and of Brunerie, de Boer, Lumsdaine, and Mörtberg, covering $\Pi$-types, $\Sigma$-types, identity types, $W$-types, and a universe.
- General algebraic frameworks for dependent type theories and higher inductive types.

The general question asks for a precise admissible class covering universes and substitutional equalities, together with either a uniform initiality proof for the term model built from well-typed raw syntax or an obstruction to a theorem of that scope. Constructing an initial algebraic model does not by itself identify it with the model obtained from raw syntax.

## What would settle it

A precise general mathematical definition of admissible systems of inference rules for dependent type theories (covering realistic proof-assistant systems with universes and substitutional equalities) together with a general proof that the term model built from raw well-typed syntax is initial in the category of models for every system in that class, or an explicit obstruction showing why no uniform theorem of that scope holds. Proving initiality only for one fixed small presentation of Martin-Löf type theory, or replacing raw well-typed syntax by an a priori initial algebraic signature without proving equivalence to raw syntax, does not settle Voevodsky's general conjecture.

## Status

Voevodsky (2017) formulated the general problem of defining a general class of systems of inference rules and proving the Initiality Conjecture uniformly as open research; this page does not certify its present status. Initiality has been proved for specific concrete type theories (Streicher 1988 for a decorated Calculus of Constructions, and later formalized work by de Boer, Brunerie, Lumsdaine, and Mörtberg for a specific Martin-Löf type theory), while uniform initiality across rich dependent type theories with arbitrary universes remains an active foundational problem.

## Sources

- V. Voevodsky, "Models, Interpretations and the Initiallity Conjectures", extended abstract, *Bulletin of Symbolic Logic* / Logic Colloquium 2017 Martin-Löf special session, August 2017, <https://www.math.ias.edu/Voevodsky/files/files-annotated/Dropbox/Unfinished_papers/Type_systems/Notes_on_Type_Systems/2017_LC_Martin-Lof_special_session/BSL_extended_abstract.pdf>: Abstract and Section 1, pp. 1–4 (term C-systems, abstract C-system models, statement of the Initiality Conjecture, Streicher's special case, and the open problem of formulating and proving the general conjecture).
