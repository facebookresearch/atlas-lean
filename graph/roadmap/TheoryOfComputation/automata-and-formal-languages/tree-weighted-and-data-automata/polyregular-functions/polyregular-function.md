# Polyregular function

A polyregular function is a string function computed by a for-program, and it is first-order polyregular when a first-order definable for-program computes it.

A string-to-string function $f \colon \Sigma^* \to \Gamma^*$ is *polyregular* if some [for-program](for-program.md) computes it. It is *first-order polyregular* if some first-order definable for-program computes it, that is, a for-program whose Boolean variables are only updated by `P := true`.

## Remarks

Other descriptions use pebble transducers (Milo, Suciu and Vianu [17]) or higher-order programs ([3], Section 4); see Bojańczyk, Kiefer and Lhote, Section 3 after Definition 5. The [MSO characterization](polyregular-functions-are-string-to-string-mso-interpretations.md) gives a logical description.

## Depends on

- [For-program](for-program.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 3, Definition 5 and the paragraph after it.
