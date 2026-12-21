# Definition of reflexive transitive closure

Let $r$ be a binary relation on a type and let $a$ be an element. Starting from $a$, its reflexive transitive closure reaches $a$ immediately. If it reaches $b$ and $r(b,c)$ holds, it reaches $c$. These are its generating rules.

## Sources

- Mathlib, [`Relation.ReflTransGen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Relation.lean#L382 "Relation.ReflTransGen").
