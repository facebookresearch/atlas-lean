# First-order polyregular functions are exactly the first-order string-to-string interpretations

A string function is computed by a first-order definable for-program if and only if it is a first-order interpretation on the ordered model.

**Theorem (Bojańczyk, Kiefer, Lhote).** A string-to-string function is [first-order polyregular](polyregular-function.md) if and only if it is a first-order string-to-string interpretation, that is, the corresponding map on [ordered models](string-to-string-mso-interpretation.md) is a first-order interpretation for input strings of length at least two.

## Depends on

- [Polyregular function](polyregular-function.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Definable enumerators are programmable](definable-enumerators-are-programmable.md)
- [First-order formulas are computed by first-order for-programs](first-order-formulas-are-computed-by-first-order-for-programs.md)
- [Reachability in first-order for-programs is first-order definable](reachability-in-first-order-for-programs-is-first-order-definable.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, Theorem 7 item 2, and the proof of its inclusion of first-order interpretations in first-order polyregular functions (the second part of the proof of Theorem 7, from a definable enumerator of the output tuples and the evaluation of the output letter by Lemma 6).
