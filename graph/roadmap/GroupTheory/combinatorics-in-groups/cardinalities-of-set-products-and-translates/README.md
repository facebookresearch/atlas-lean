# Cardinalities of set products and translates

For subsets $S,T$ of any set with a binary multiplication, let $ST$ be the set of all $st$ with $s\in S$ and $t\in T$. Then $|ST|\le |S|\,|T|$ in cardinal arithmetic. There is no finiteness or nonemptiness assumption.

## Idea

Compare the values of the multiplication map with the pairs of inputs. For a translate, there is just one fixed group element acting on the set.

## Statements

- [A cardinal bound for a set product](product-cardinal-bound.md) — `Cardinal.mk_mul_le`.
- [A translate preserves cardinality](translate-cardinality.md)
- [When a product set is finite](finite-product-criterion.md)

## In Mathlib

- [Cardinality under a nonzero scalar in an action with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Pointwise/Set/Card.lean#L30 "Cardinal.mk_smul_set₀")
