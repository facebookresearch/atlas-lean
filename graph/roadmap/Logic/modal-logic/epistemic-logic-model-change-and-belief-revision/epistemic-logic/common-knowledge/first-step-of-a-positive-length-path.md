# First step of a positive-length path

Let $R$ be a binary relation on a set $W$. Write $x R^+ z$ when some finite $R$-path
from $x$ to $z$ has positive length, and $x R^{\ast} z$ when there is a finite $R$-path
from $x$ to $z$ of length zero or more. Paths may repeat vertices. For all $x,z\in W$,

$$
x R^+ z \quad\Longleftrightarrow\quad \exists y\in W,\; x R y \land y R^{\ast} z.
$$

## Sources

- Mathlib, [`Relation.TransGen.head'_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Relation.lean#L611 "Relation.TransGen.head'_iff").
