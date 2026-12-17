# Ideals of a DVR ordered by their exponents

Let $A$ be a discrete valuation ring with maximal ideal $\mathfrak m$. Its ideals, ordered by
inclusion, are order-isomorphic to $\mathbb N\cup\{\infty\}$ with the **reverse** of its usual
order. The index assigned to an ideal is the additive valuation of a generator, using
value $\infty$ for zero. The inverse correspondence sends $\infty$ to the zero ideal and every finite index
$n$ to $\mathfrak m^n$. In particular, the unit ideal corresponds to $0$, and every nonzero
ideal has exactly one finite index.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §20, p. 94, paragraph following Example 20.1.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, §23.1, formula (23.1.3) and the following identification of the maximal ideal, p. 138.

Milne describes the nonzero ideals. The pinned order isomorphism also accounts for the zero ideal.

- Pinned formal statement: [IsDiscreteValuationRing.idealOrderIsoENat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/Basic.lean#L510 "IsDiscreteValuationRing.idealOrderIsoENat").
- For a fixed irreducible $\pi$, identification of the ideal at finite index $n$ with $(\pi^n)$: [IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DiscreteValuationRing/Basic.lean#L542 "IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible").
