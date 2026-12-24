# Variable-leaf count of a formula

For an arithmetic formula tree $T$ over a field $F$ in a finite set $X$ of variables, let $L_{\mathrm{var}}(T)$ be the cardinality of the set of leaf positions labelled by variables from $X$. Each such position contributes $1$, even if the same variable also occurs elsewhere. A constant leaf contributes $0$, as does every internal gate.

## Depends on

- [Arithmetic formula trees](arithmetic-formula-trees.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Sources

- P. Chatterjee, M. Kumar, A. She and B. L. Volk, [*Quadratic Lower Bounds for Algebraic Branching Programs and Formulas*](https://benleevo.lk/pdf/abp-lower-bound.pdf), Computational Complexity (2022), authors' copy, §1.3 and §5.2, opening paragraph on p. 27, for the size convention on leaves, not a bound for formulas with division.
- N. Kayal and R. Saptharishi, [*A selection of lower bounds for arithmetic circuits*](https://www.tcs.tifr.res.in/~ramprasad/assets/pubs/lowerbounds_birk.pdf), in *Perspectives in Computational Complexity* (2014), authors' copy, §3.2.1, proof of Lemma 7 and Observation 8, for counting leaves by variable label.
