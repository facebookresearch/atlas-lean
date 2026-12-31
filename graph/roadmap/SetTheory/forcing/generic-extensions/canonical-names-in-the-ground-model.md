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
- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md): form the values and the set $\dot G$ in $M$ by Separation, Replacement, Pairing and Union.
- [Δ₀ formulas are absolute for transitive classes](../../axiomatic-set-theory/transitive-models-and-absoluteness/delta-zero-absoluteness.md): a function in $M$ on a transitive set satisfies the recursion in the sense of $M$ exactly when it satisfies it in the ambient universe.
- [Equality of Kuratowski pairs](../../axiomatic-set-theory/equality-of-kuratowski-pairs.md): treat functions as sets of ordered pairs.
- [The union of a set of transitive sets is transitive](../../axiomatic-set-theory/union-of-transitive-sets-transitive.md): glue such functions defined at the members of $x$.

## Sources

- Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §6, Theorems 32 and 34, and §8, Definitions 47 and 50 and Lemma 51 (not read; unverified).
