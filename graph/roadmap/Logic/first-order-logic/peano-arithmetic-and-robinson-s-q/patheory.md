# Peano arithmetic

Peano arithmetic is Robinson's arithmetic Q together with the induction axiom for every formula with any
number $k$ of parameters. This is full Peano arithmetic: induction is available for formulas with
parameters, as in the textbook.

## Remarks

This is a set of first-order sentences, not a single second-order induction axiom. The universally closed instances use the [arithmetic language](arithmetic-language.md), including multiplication.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.PATheory`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L197-L198), the formal definition.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §3.7, pp. 269–270, the universal closures of the induction formulas for Peano arithmetic. This citation is for the induction scheme, not an identification of the two presentations’ base axiom lists.
