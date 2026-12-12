# The residue field map of a local homomorphism

Let $f:A\to B$ be a local homomorphism of commutative local rings with maximal ideals $\mathfrak m_A$ and $\mathfrak m_B$. Its induced homomorphism on residue fields is given by

$$
A/\mathfrak m_A\longrightarrow B/\mathfrak m_B,\qquad a+\mathfrak m_A\longmapsto f(a)+\mathfrak m_B.
$$

## Remarks

The [induced map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Basic.lean#L95 "IsLocalRing.ResidueField.map") uses the original local homomorphism. Its [value on a residue class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Basic.lean#L120 "IsLocalRing.ResidueField.map_residue") specifies the displayed formula.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.155.9, Tag 04GT](https://stacks.math.columbia.edu/tag/04GT), bottom arrow of the first diagram, for the map on residue fields of the given local map; [§10.18, Tag 07BH](https://stacks.math.columbia.edu/tag/07BH), paragraph before Example 10.18.2, for the map arising from localized rings.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, §(1.6), pp. 3–4, the quotient map and the induced homomorphism on classes.
