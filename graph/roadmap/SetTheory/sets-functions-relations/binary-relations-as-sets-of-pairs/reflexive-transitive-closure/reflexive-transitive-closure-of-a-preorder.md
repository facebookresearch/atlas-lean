# Reflexive transitive closure of a preorder

Let $R$ be a binary relation on a set $X$. Suppose $x\,R\,x$ for every $x\in X$ and that $x\,R\,y$ and $y\,R\,z$ imply $x\,R\,z$ for every $x,y,z\in X$. Then the [reflexive transitive closure](definition-of-reflexive-transitive-closure.md) of $R$ equals $R$:

$$
R^*=R.
$$

## Sources

- Mathlib, [`Relation.reflTransGen_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Relation.lean#L748-L753).
