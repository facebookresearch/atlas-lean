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

- [Membership induction for ZF sets](membership-induction-for-zf-sets.md): for the check names, the induction takes place in the ambient universe with $G$ fixed. Transitivity of $M$ puts every $y\in x$ in $M$ when $x\in M$.
- [Equality of Kuratowski pairs](../../axiomatic-set-theory/equality-of-kuratowski-pairs.md): in $\check x$ the first coordinates paired with a condition in $G$ are exactly $\check y$ for $y\in x$, since $1_P\in G$. In $\dot G$ they are exactly $\check p$ for $p\in G$: the second coordinate of $(\check p,p)$ selects the condition itself.

## Sources

- Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §8, Definitions 47 and 50 and Lemmas 48 and 51 (not read; unverified).
