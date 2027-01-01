# Commuting probability

For a set $M$ with a binary multiplication, let $Q(M)=\{(a,b)\in M\times M:ab=ba\}$. For any set $X$, let $N(X)$ be its cardinality if it is finite, and zero otherwise. The commuting probability of $M$ is the rational number $N(Q(M))/N(M)^2$, where division by zero gives zero. Thus the definition also assigns zero to the empty set and to infinite sets. It does not assume associativity or an identity.

## Idea

For a nonempty finite set, choose two elements independently and uniformly. Each ordered pair has the same chance of being chosen, so comparing the two possible product orders gives exactly the fraction in the definition.

Source: Mathlib, [commProb](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CommutingProbability.lean#L38 "commProb").

## Statements

- [The fraction of ordered pairs that commute](commuting-fraction.md) — `commProb`.
- [Commuting probability one detects commutativity](probability-one.md) — characterizes the largest possible fraction in the finite nonempty case.
- [Commuting probability from conjugacy classes](probability-from-classes.md) — specializes the definition to groups and expresses its numerator through conjugation.
- [The five-eighths bound for commuting probability](five-eighths-bound.md) — bounds the probability for finite nonabelian groups.
- [Subgroup monotonicity of commuting probability](subgroup-monotonicity.md) — compares a finite group with any of its subgroups.
