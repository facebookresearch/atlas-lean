# Counting CTL

Construct satisfaction for the recursively nested syntax `Formula` and
`Constraint`, obeying `SatisfactionLaws` on finite total Kripke structures. A constrained until
counts positions strictly before its target (including repeated visits); a zero target uses the
empty prefix. Existential and universal modalities quantify over infinite runs from the current
state, and initial states play no role.

`InFragment .natural false` is CCTL; `.one false` is CCTL₁; `.integer false` is CCTL±;
`.signedOne false` is CCTL±1. Setting the Boolean flag to `true` gives each corresponding
CCTL∧ variant, including CCTL∧±1. Integer values have the binary representation `binaryEncoding`.
The associated decision problems are `ModelChecking` and `Satisfiable`.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, LMCS 9(1:3), 2013, Definitions 2.1–2.3, arXiv:1211.4651v4, https://arxiv.org/abs/1211.4651v4 and https://doi.org/10.2168/LMCS-9(1:3)2013.
