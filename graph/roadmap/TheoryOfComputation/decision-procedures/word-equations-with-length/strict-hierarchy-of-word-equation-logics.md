# Strict hierarchy of word equations with length and regular constraints

Adding length constraints or regular constraints to word equations strictly increases the languages they express, the two extensions are incomparable, and adding both strictly exceeds either alone, while staying within the recursively enumerable languages.

For a finite alphabet $\Sigma$, let $\mathrm{RE}_\Sigma$ be the class of recursively enumerable languages over $\Sigma$, those accepted by a Turing machine. There is a constant $N$ such that the following holds for every finite alphabet $\Sigma$ with more than $N$ letters, that is, every "sufficiently large" finite alphabet. For each $T \in \{\text{WE + LEN},\ \text{WE + REG}\}$,

$$\mathcal L_\Sigma(\text{WE}) \subsetneq \mathcal L_\Sigma(T) \subsetneq \mathcal L_\Sigma(\text{WE + LEN + REG}) \subseteq \mathrm{RE}_\Sigma,$$

and neither of $\mathcal L_\Sigma(\text{WE + LEN})$ and $\mathcal L_\Sigma(\text{WE + REG})$ contains the other. Moreover, for the alphabet $\Sigma$ of the six letters $a$, $b$, $c$, $d$, `@` and `$`, some recursively enumerable language over $\Sigma$ is not expressible in WE + LEN + REG over $\Sigma$.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md)

## Proof depends on

- [A regular language not expressible by word equations with length constraints](regular-language-not-expressible-with-length-constraints.md)
- [A language with a central letter not expressible by word equations with regular constraints](central-letter-language-not-expressible-with-regular-constraints.md)
- [A recursively enumerable language not expressible by word equations with length and regular constraints](re-language-not-expressible-with-length-and-regular-constraints.md)

## Remarks

The source's claims beyond the statement above. Day, Ganesh, Grewal, Konefal and Manea (Theorem 4, p. 349): “For T ∈ {WE + LEN, WE + REG}, the following strict inclusions hold: L(WE) ⊂ L(T) ⊂ L(WE + LEN + REG) ⊂ RE. Moreover, L(WE + REG) and L(WE + LEN) are incomparable.” Its proof (p. 349): “Theorem 3 establishes the strictness of the inclusion L(WE + LEN + REG) ⊂ RE.” The proof of Theorem 3 (p. 339) sets “Σ = {a, b, c, d, @, `$`}”.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Remark 1 (a sufficiently large alphabet), Theorem 4 and its proof, Section 3 (opening paragraph, p. 337: every expressed language is recursively enumerable, and the strict inclusions of L(WE) from Karhumäki, Mignosi and Plandowski and from Büchi and Senger; and the paragraph before Lemma 6), Lemma 6, Lemma 8 and Theorem 3.
