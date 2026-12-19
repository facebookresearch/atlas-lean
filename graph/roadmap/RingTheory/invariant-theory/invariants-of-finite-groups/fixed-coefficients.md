# The coefficients of the polynomial of translates are invariant

Let a finite group $G$ act by ring automorphisms on a commutative ring $A$ with identity. For $a\in A$ put $P_a(T)=\prod_{h\in G}(T-h(a))$. For every $j\ge 0$ the coefficient of $T^j$ in $P_a$ belongs to $A^G$: each $g\in G$ fixes that coefficient.

## Remarks

The [coefficient invariance theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Basic.lean#L126 "MulSemiringAction.smul_coeff_charpoly") quantifies over all coefficient indices. See also [The polynomial of the translates of a ring element](polynomial-of-translates.md).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, solution of Exercise (10.22), p. 194 (invariance of the coefficients).
- The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.3, <https://stacks.math.columbia.edu/tag/0H34>, opening of the proof.
