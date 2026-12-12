# String-to-string MSO interpretations are closed under composition

The composite of two string-to-string MSO interpretations is a string-to-string MSO interpretation, although the substitution argument that works for first-order interpretations fails for MSO.

**Corollary (Bojańczyk, Kiefer, Lhote).** If $f \colon \Sigma^* \to \Gamma^*$ and $g \colon \Gamma^* \to \Delta^*$ are [string-to-string MSO interpretations](string-to-string-mso-interpretation.md), then so is $g \circ f$.

**Remarks.** Composing interpretations of dimensions $k_1$ and $k_2$ by substituting the formulas of the first into the second replaces a set quantifier of $g$ by a quantifier over sets of $k_1$-tuples of input positions, which monadic second-order logic cannot express when $k_1 \ge 2$. The substitution works when $k_1 = 1$, which is the case of Courcelle's MSO transductions. The proof of the corollary passes through for-programs, and the source knows no direct proof.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Polyregular functions are closed under composition](polyregular-functions-are-closed-under-composition.md)
- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-string-to-string-mso-interpretations.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 1 (the paragraph on composition), Section 2.1, the paragraph "Composition", and Section 4, Corollary 8 with the paragraph after it.
