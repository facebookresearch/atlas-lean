# Valuation of forcing names and the generic extension

Let $M$ be a transitive model of ZFC, $(P, \le, 1_P) \in M$ a forcing notion and $G$ a filter on
$P$. Every element $\dot x \in M$ is used as a *name*. Its *$G$-interpretation* is defined by
recursion on the well-founded relation "$\dot y \mathrel{R} \dot x$ iff $(\dot y, u) \in \dot x$ for
some $u$":

$$\dot x^G = \{\dot y^G : \exists p \in G\ (\dot y, p) \in \dot x\}.$$

The *extension* of $M$ by $G$ is $M[G] = \{\dot x^G : \dot x \in M\}$; when $G$ is $M$-generic it is
a *generic extension*.

The recursion takes place in the ambient universe. It does not require $G\in M$.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)

## Proof depends on

- [Existence and uniqueness of valuation on a transitive set](valuation-on-a-transitive-set.md)
- [Transitive closure in ZF without Foundation](../../axiomatic-set-theory/zermelo-fraenkel-axioms/transitive-closure-without-foundation.md), for the class interpretation

## Expansion

Check the ground-model convention and the use of arbitrary sets as names in Definitions 44 and 53. For a transitive set model the range is a set by ambient Replacement. For a definable transitive proper class, use compatible valuations on transitive sets of names to define the interpretation as a class function. No set-sized range is asserted in that case.

## Sources

- Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §8, Definition 44, and §9, Definition 53 (not read; unverified).
