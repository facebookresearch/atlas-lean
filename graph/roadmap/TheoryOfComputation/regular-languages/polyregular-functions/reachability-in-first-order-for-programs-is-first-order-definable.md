# Reachability in first-order for-programs is first-order definable

In a first-order definable for-program, the reachability relation on program states is definable by a first-order formula.

**Lemma (Bojańczyk).** For a first-order definable [for-program](for-program.md), the reachability relation on the program's states is definable in first-order logic over the ordered model of the input word.

## Depends on

- [For-program](for-program.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

None.

## Expansion

The source cites this as Lemma 5.3 of M. Bojańczyk, "Polyregular functions" (arXiv:1810.08760), explaining that it is the reason for the name "first-order definable", and uses it for the inclusion of the first-order polyregular functions in the first-order interpretations. It does not define program states or the reachability relation, and the lemma is proved only in the cited unrefereed source. An expansion needs a precise definition of the states of a for-program and of reachability between them, a statement of the lemma for those definitions, and a settled source for its proof.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 3, the paragraph after Figure 1 (the reason for the name "first-order definable") and Section 4, the paragraph before the inclusion (1).
