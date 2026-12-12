# Polyregular functions are exactly the string-to-string MSO interpretations

Polyregular functions, the string functions computed by simple imperative programs with nested for-loops, are exactly the string-to-string MSO interpretations, which allow output positions to be represented by tuples of input positions.

**Theorem (Bojańczyk, Kiefer, Lhote).** A string-to-string function is [polyregular](polyregular-function.md) if and only if it is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md).

## Remarks

The source's claims beyond the statement above. Bojańczyk, Kiefer and Lhote (Abstract): "In particular, the output length is polynomial in the input length, as opposed to mso transductions, which have output of linear length."

## Depends on

- [Polyregular function](polyregular-function.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [First-order polyregular functions are exactly the first-order string-to-string interpretations](first-order-polyregular-functions-are-first-order-interpretations.md)
- [Polyregular functions factor through a letter-to-letter rational function](polyregular-functions-factor-through-a-rational-function.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, Theorem 7 item 1 and the derivation of item 1 from item 2 and Lemma 9 after Lemma 9, and the Abstract.
