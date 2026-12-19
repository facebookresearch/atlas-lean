# Restricted series form an additive subgroup

Let $R$ be a normed ring. For any set $S$ and any real weight function $c$ on $S$, there is an additive subgroup of the formal series ring in the variables $S$ whose elements are exactly the series restricted at $c$. It contains zero and is closed under addition and additive inverses with the operations of the ambient series ring. No ultrametric hypothesis on $R$ is needed for this additive subgroup.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for the additive closure included in the standard subring over a complete ultrametric field; the declaration makes only the normed-ring assumption.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.IsRestricted.addSubgroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L137 "MvPowerSeries.IsRestricted.addSubgroup").
