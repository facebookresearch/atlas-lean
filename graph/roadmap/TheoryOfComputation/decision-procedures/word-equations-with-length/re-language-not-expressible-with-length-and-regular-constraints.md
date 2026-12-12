# A recursively enumerable language not expressible by word equations with length and regular constraints

Over one specific six-letter alphabet, word equations with length and regular constraints do not express every recursively enumerable language.

Let $\Sigma$ be the alphabet of the six distinct letters $a$, $b$, $c$, $d$, `@` and `$`. Some recursively enumerable language $L \subseteq \Sigma^*$, that is, one accepted by a Turing machine, is not expressible in WE + LEN + REG over $\Sigma$: no formula $\psi$ of WE + LEN + REG has a variable $x$ with $\{h(x) : h \text{ an assignment satisfying } \psi\} = L$. The statement concerns this alphabet only.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../context-sensitive-languages/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Day, Ganesh, Grewal, Konefal and Manea (Section 1, p. 325): “The inclusion L(WE + LEN + REG) ⊂ RE is relevant to the open problem regarding the decidability status for satisfiability in this logic, which is of importance in the field of string solving. In particular, if the inclusion were not strict, but rather an equality, then satisfiability would necessarily be undecidable.” The same source (Section 3, p. 338): “The existence of examples of recursively enumerable languages which are not expressible is a necessary condition for having a decidable satisfiability problem, and if we wish to settle this open problem we must also settle the existence of such examples.”

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Theorem 3 and its proof (Claims 1–7, growth functions; the proof fixes the alphabet of the letters $a$, $b$, $c$, $d$, `@` and `$`), Lemma 4, Section 2.2 (Lemma 5), and Sections 1 and 3 (the decidability remarks quoted above).
