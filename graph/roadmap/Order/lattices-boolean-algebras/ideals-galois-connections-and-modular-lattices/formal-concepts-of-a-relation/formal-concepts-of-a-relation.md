# Formal concepts of a relation

Let $X$ be a type of objects, $Y$ a type of attributes, and $R$ a relation from $X$ to $Y$. A formal concept consists of an extent $E\subseteq X$ and an intent $T\subseteq Y$. The intent contains exactly the attributes related by $R$ to every object in $E$ (with the object as first argument), and the extent consists exactly of the objects related to every attribute in $T$. A condition quantified over an empty set holds vacuously.

## Sources

- Mathlib, [`Concept`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Concept.lean#L260 "Concept").
