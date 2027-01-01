# String-to-string MSO interpretations are closed under composition

The composite of two string-to-string MSO interpretations is a string-to-string MSO interpretation.

**Corollary (Bojańczyk, Kiefer, Lhote).** If $f \colon \Sigma^* \to \Gamma^*$ and $g \colon \Gamma^* \to \Delta^*$ are [string-to-string MSO interpretations](string-to-string-mso-interpretation.md), then so is $g \circ f$.

## Remarks

In Section 2.1 (Composition), Bojańczyk, Kiefer and Lhote explain why straightforward substitution fails: a set variable in the second interpretation may have to range over sets of tuples. For dimension one see Courcelle [8, Theorem 7.14]. The general argument passes through for-programs via Theorem 7 (Section 4, after Corollary 8).

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Polyregular functions are closed under composition](polyregular-functions-are-closed-under-composition.md)
- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-string-to-string-mso-interpretations.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 1 (the paragraph on composition), Section 2.1, the paragraph "Composition", and Section 4, Corollary 8 with the paragraph after it.
