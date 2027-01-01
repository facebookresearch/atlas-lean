# Inverse images of regular languages under MSO interpretations are regular

The inverse image of a regular language under a string-to-string MSO interpretation is regular.

**Corollary (Bojańczyk, Kiefer, Lhote).** If $f \colon \Sigma^* \to \Gamma^*$ is a [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) and $L \subseteq \Gamma^*$ is a regular language, then $f^{-1}(L) = \{w \in \Sigma^* \mid f(w) \in L\}$ is regular.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-string-to-string-mso-interpretations.md)

## Expansion

The source states this in its introduction as a consequence of the main theorem: the statement is true for polyregular functions, and, as for closure under composition, this is the reason that it holds for string-to-string MSO interpretations. The proceedings give no proof for polyregular functions and cite none; the full version cites Theorem 1.7 of M. Bojańczyk, "Polyregular functions" (arXiv:1810.08760), in its Appendix A only for the decidability of the emptiness of $f^{-1}(L)$ for polyregular $f$ and regular $L$, a different statement. So a settled source for the preservation of regular languages by inverse images of polyregular functions is needed before this page can be proved.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 1, the paragraph introducing the corollaries (a) and (b) of the main result.
