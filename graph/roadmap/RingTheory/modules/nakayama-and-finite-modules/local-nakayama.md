# Local Nakayama: vanishing over the residue field

Let $A$ be a commutative local ring with maximal ideal $\mathfrak m$ and residue field
$k=A/\mathfrak m$. For a finitely generated $A$-module $M$,

$$
M=0\quad\Longleftrightarrow\quad M\otimes_A k=0.
$$

## Remarks

In [IsLocalRing.subsingleton_tensorProduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Module.lean#L91 "IsLocalRing.subsingleton_tensorProduct") the residue field is written on the left of the tensor product. Over the
commutative ring $A$ the symmetry $k\otimes_A M\simeq M\otimes_A k$ identifies these forms.
A module is zero precisely when its additive group has only one element.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, vanishing of a finite module over a local ring is posed as Exercise 10.17(1), p. 62, and proved in its solution, p. 193, using the tensor product with the residue field on the right.
