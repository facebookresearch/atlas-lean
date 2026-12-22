# One-sided group axioms

Let $G$ carry a multiplication, a distinguished element $1$, and an operation $a\mapsto a^{-1}$. Suppose multiplication is associative and every $a\in G$ satisfies $1a=a$ and $a^{-1}a=1$. These data give a group structure on $G$ with the specified multiplication, identity and inverse.

## Idea

In a multiplication table, a left identity specifies the identity row, not the identity column. This construction lets you verify the laws consistently on the left without a second set of checks on the right.

## Statements

- [Constructing a group from left identities and inverses](constructing-a-group-from-left-identities-and-in.md) — `Group.ofLeftAxioms`.
- [Constructing a group from right identities and inverses](constructing-a-group-from-right-identities-and-i.md) — gives the right-handed counterpart to the construction from left-sided laws.

## In Mathlib

- [Equality of group structures with the same multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Ext.lean#L145 "Group.ext")
