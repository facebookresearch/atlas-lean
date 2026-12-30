# Canonical names in the ground model

Let $M$ be a transitive model of ZFC, $(P, \le, 1_P) \in M$ a forcing notion and $G$ a filter on
$P$. The *canonical name* of $x \in M$ is defined by $\in$-recursion as
$\check x = \{(\check y, 1_P) : y \in x\}$, and $\dot G = \{(\check p, p) : p \in P\}$ is the
canonical name of the filter.

Koepke states that $\check x$ belongs to $M$ for every $x\in M$ and that $\dot G$ belongs to $M$. The parameter for these constructions is the forcing notion, not the filter $G$.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)

## Proof depends on

- [Foundation is equivalent to ∈-induction over ZF without Foundation](../../axiomatic-set-theory/zermelo-fraenkel-axioms/foundation-equivalent-to-epsilon-induction.md)

## Expansion

- The recursion for $x\mapsto\check x$ exists in the ground model.
- Its values agree with the ambient recursion on members of $M$.
- The set of pairs defining $\dot G$ exists in $M$ and agrees with the displayed set.

## Sources

- Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §6, Theorems 32 and 34, and §8, Definitions 47 and 50 and Lemma 51 (not read; unverified).
