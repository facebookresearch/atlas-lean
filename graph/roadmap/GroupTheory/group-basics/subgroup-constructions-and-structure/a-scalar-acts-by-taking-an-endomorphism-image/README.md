# A scalar acts by taking an endomorphism image

Let a monoid $M$ act on a group $G$ by endomorphisms, so each map $x\mapsto a\cdot x$ preserves multiplication and the identity. For any $a\in M$ and subgroup $H\le G$, the pointwise action $a\cdot H$ equals the image subgroup of $H$ under that endomorphism.

## Idea

Fix the scalar and follow elements forward under its action. This viewpoint needs no inverse for the scalar: even if distinct elements arrive at the same place, their image still makes sense.

## Statements

- [Acting on a subgroup takes its image under an endomorphism](acting-on-a-subgroup-takes-its-image-under-an-en.md) — `Subgroup.pointwise_smul_def`.

## In Mathlib

- [Membership under a nonzero scalar from a group with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Subgroup.lean#L36 "Subgroup.mem_pointwise_smul_iff_inv_smul_mem₀")
