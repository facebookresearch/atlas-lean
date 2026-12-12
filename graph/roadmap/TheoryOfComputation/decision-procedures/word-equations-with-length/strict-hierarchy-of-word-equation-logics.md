# Strict hierarchy of word equations with length and regular constraints

Adding length constraints or regular constraints to word equations strictly increases the languages they express, the two extensions are incomparable, and adding both strictly exceeds either alone, while staying within the recursively enumerable languages.

Let $\Sigma$ be a finite alphabet with at least three letters, and let $\mathrm{RE}_\Sigma$ be the class of recursively enumerable languages over $\Sigma$, those accepted by a Turing machine. For each $T \in \{\text{WE + LEN},\ \text{WE + REG}\}$,

$$\mathcal L_\Sigma(\text{WE}) \subsetneq \mathcal L_\Sigma(T) \subsetneq \mathcal L_\Sigma(\text{WE + LEN + REG}) \subseteq \mathrm{RE}_\Sigma,$$

and neither of $\mathcal L_\Sigma(\text{WE + LEN})$ and $\mathcal L_\Sigma(\text{WE + REG})$ contains the other. If $\Sigma$ is the alphabet of the six letters $a$, $b$, $c$, $d$, `@` and `$`, the last inclusion is strict as well.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../context-sensitive-languages/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md)

## Proof depends on

- [A regular language not expressible by word equations with length constraints](regular-language-not-expressible-with-length-constraints.md)
- [A language with a central letter not expressible by word equations with regular constraints](central-letter-language-not-expressible-with-regular-constraints.md)
- [A recursively enumerable language not expressible by word equations with length and regular constraints](re-language-not-expressible-with-length-and-regular-constraints.md)

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Theorem 4 and its proof, Section 3 (opening paragraph: every expressed language is recursively enumerable; and the paragraph before Lemma 6), Lemma 6, Lemma 8 and Theorem 3.
