# String-to-string MSO interpretations are closed under composition

The composite of two string-to-string MSO interpretations is a string-to-string MSO interpretation, although the substitution argument that works for first-order interpretations fails for MSO.

**Corollary (Bojańczyk, Kiefer, Lhote).** If $f \colon \Sigma^* \to \Gamma^*$ and $g \colon \Gamma^* \to \Delta^*$ are [string-to-string MSO interpretations](string-to-string-mso-interpretation.md), then so is $g \circ f$.

## Remarks

The source's claims beyond the statement above. Bojańczyk, Kiefer and Lhote (Section 2.1, "Composition", for the substitution of the formulas of $I_1$ into $I_2$ when composing interpretations of dimensions $k_1$ and $k_2$): "This idea does not work for mso in general, since set quantification in I2 would need to be replaced by quantification over sets of k1-tuples. It does work when k1 = 1. This essentially corresponds to Courcelle's transductions, for which closure under composition follows naturally [8, Theorem 7.14]." (Section 4, after Corollary 8): "By using Theorem 7, the proof of the corollary passes through for-programs. We are not aware of any direct proof that does not exploit the equivalence to polyregular functions."

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Polyregular functions are closed under composition](polyregular-functions-are-closed-under-composition.md)
- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-string-to-string-mso-interpretations.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 1 (the paragraph on composition), Section 2.1, the paragraph "Composition", and Section 4, Corollary 8 with the paragraph after it.
