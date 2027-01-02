# Extended differentials in an algebra pushout

In a pushout $B=S\otimes_R A$, there are two ways to express the relative differentials of $B$ over $S$: extend the base scalars from $R$ to $S$, or extend the differential coefficients from $A$ to $B$. The first group, proved in Mathlib, gives both comparisons and their localization analogue; the second group of articles goes one step further and compares differentials with additional coefficient modules.

## The base-change maps for differentials

- [Extending the base ring of relative differentials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L181 "KaehlerDifferential.tensorKaehlerEquivBase")
- [A scalar tensored with an arbitrary differential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L204 "KaehlerDifferential.tensorKaehlerEquivBase_tmul")
- [Extending differential coefficients to the pushout algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L237 "KaehlerDifferential.tensorKaehlerEquiv")
- [The inverse comparison on the differential of a pure tensor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L281 "KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul")
- [Localizing relative differentials together with the base and the algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L221 "KaehlerDifferential.isLocalizedModule")

## Further extension of coefficients

- [Coefficient Pushout Ring Square](coefficient-pushout-ring-square.md)
- [Coefficient Base Change Map Of Ring Square Of Algebra](coefficient-base-change-map-of-ring-squa.md)
- [Coefficient Base Change Map Of Ring Square Of Algebra tmul D](coefficient-base-change-map-of-ring-squa-2.md)
- [Coefficient Pushout Equiv](coefficient-pushout-equiv.md)
- [Coefficient Pushout Equiv tmul D](coefficient-pushout-equiv-tmul-d.md)
- [Coefficient Pushout Equiv symm tmul D](coefficient-pushout-equiv-symm-tmul-d.md)
- [Coefficient Pushout Equiv tmul D eq ring Square](coefficient-pushout-equiv-tmul-d-eq-ring.md)
- [Coefficient Pushout Equiv to Linear Map eq ring Square](coefficient-pushout-equiv-to-linear-map.md)
- [Coefficient Base Change Map Of Ring Square bijective of pushout](coefficient-base-change-map-of-ring-squa-3.md)

## Related results

- [Exactness at the middle of the tower sequence for differentials](../k-hler-differentials/tower-sequence-exact-at-the-middle.md)
- [Stacks 0H8Y](../../de-rham-complexes-and-connections/basic/is-base-change-exterior-power-and-de-rha.md)
