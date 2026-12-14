# The product of all translates lies in the fixed subring

Let $G$ act by ring automorphisms on a commutative ring $A$ with identity, with $G$ finite. For $a\in A$ its group norm is $N_G(a)=\prod_{h\in G}h(a)$. For each $g\in G$ one has $g(N_G(a))=N_G(a)$; thus the norm takes its values in $A^G$.

## Remarks

The [invariant product theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/GroupWithZero/Action.lean#L85 "Finset.smul_prod_perm") only needs the underlying commutative monoid, with the group acting by monoid automorphisms.

## Sources

- The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.8, <https://stacks.math.columbia.edu/tag/0BRI>, proof (invariance of the product used for prime conjugacy).
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (10.22), solution p. 194 (invariance of the elementary symmetric functions of the translates, including their product).
- Jack Jeffries, *Rings of Invariants of Finite Groups*, IIT Dharwad lecture notes, PDF of 5 August 2025, <https://jack-jeffries.github.io/files/IndiaLectures.pdf>, §1, p. 4, norm formula before Proposition 1.4 (polynomial-ring case).
