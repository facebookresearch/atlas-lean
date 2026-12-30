# Evaluation of canonical names

Let $M$ be a transitive model of ZFC, $(P, \le, 1_P) \in M$ a forcing notion and $G$ a filter on
$P$. Koepke states that under interpretation by $G$ the canonical names satisfy
$\check x^G = x$ for every $x \in M$ and $\dot G^G = G$, and hence that
$M \cup \{G\} \subseteq M[G]$.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Valuation of forcing names and the generic extension](valuation-of-forcing-names.md)
- [Canonical names in the ground model](canonical-names-in-the-ground-model.md)

## Proof depends on

- [Foundation is equivalent to ∈-induction over ZF without Foundation](../../axiomatic-set-theory/zermelo-fraenkel-axioms/foundation-equivalent-to-epsilon-induction.md)
- [Equality of Kuratowski pairs](../../axiomatic-set-theory/equality-of-kuratowski-pairs.md): the coordinate criterion for the pairs in the two names, stated for Mathlib's ZF sets.

## Expansion

- The first coordinates paired with conditions in $G$ in $\check x$ are exactly the names $\check y$ for $y\in x$.
- The first coordinates paired with conditions in $G$ in $\dot G$ are exactly the names $\check p$ for $p\in G$.
- The values of these two kinds of names give the two inclusions $M\subseteq M[G]$ and $\{G\}\subseteq M[G]$.

## Sources

- Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §8, Definitions 47 and 50 and Lemmas 48 and 51 (not read; unverified).
