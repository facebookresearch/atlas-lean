# One-sided group axioms

Let $G$ carry a multiplication, a distinguished element $1$, and an operation $a\mapsto a^{-1}$. Suppose multiplication is associative and every $a\in G$ satisfies $1a=a$ and $a^{-1}a=1$. These data give a group structure on $G$ with the specified multiplication, identity and inverse.

## Idea

The identity and inverse conditions can be given on the same side for every element. The two constructions differ in whether that side is left or right.

## Statements

- [Constructing a group from left identities and inverses](constructing-a-group-from-left-identities-and-in.md) — `Group.ofLeftAxioms`.
- [Constructing a group from right identities and inverses](constructing-a-group-from-right-identities-and-i.md)

## In Mathlib

- [Equality of group structures with the same multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Ext.lean#L145 "Group.ext")
