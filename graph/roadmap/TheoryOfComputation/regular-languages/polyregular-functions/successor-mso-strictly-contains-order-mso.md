# Successor-MSO string-to-string interpretations strictly contain order-MSO interpretations

Every order-MSO string-to-string interpretation is a successor-MSO string-to-string interpretation. The converse fails: for some finite alphabets $\Sigma$ and $\Gamma$ there is a function $f:\Sigma^*\to\Gamma^*$ interpretable in MSO with successor word models but not with ordered word models.

## Depends on

- [String-to-string interpretations with ordered word models](ordered-string-interpretations.md)
- [String-to-string interpretations with successor word models](successor-string-interpretations.md)

## Proof depends on

- [MSO defines position order from word successor](input-order-from-word-successor.md)
- [Successor-MSO string-to-string interpretations are not closed under composition](successor-mso-nonclosure-under-composition.md)
- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-mso-interpretations.md)

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Theorem 4(1), p. 106:5 (strict containment); §4, Corollary 8, p. 106:7 (composition in the ordered model).
