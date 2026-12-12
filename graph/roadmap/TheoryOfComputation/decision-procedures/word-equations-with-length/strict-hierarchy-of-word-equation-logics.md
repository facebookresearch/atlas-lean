# Strict hierarchy of word equations with length and regular constraints

Over sufficiently large finite alphabets, adding length constraints or regular constraints to word equations strictly increases the languages they express, the two extensions are incomparable, and adding both strictly exceeds either alone, without reaching all recursively enumerable languages.

For a finite alphabet $\Sigma$, let $\mathrm{RE}_\Sigma$ be the class of recursively enumerable languages over $\Sigma$, those accepted by a Turing machine. There is a constant $N$ such that the following holds for every finite alphabet $\Sigma$ with more than $N$ letters, that is, every "sufficiently large" finite alphabet. For each $T \in \{\text{WE + LEN},\ \text{WE + REG}\}$,

$$\mathcal L_\Sigma(\text{WE}) \subsetneq \mathcal L_\Sigma(T) \subsetneq \mathcal L_\Sigma(\text{WE + LEN + REG}) \subsetneq \mathrm{RE}_\Sigma,$$

and neither of $\mathcal L_\Sigma(\text{WE + LEN})$ and $\mathcal L_\Sigma(\text{WE + REG})$ contains the other. Moreover, the last inclusion is strict for the alphabet $\Sigma$ of the six letters $a$, $b$, $c$, $d$, `@` and `$`, whether or not it has more than $N$ letters: some recursively enumerable language over $\Sigma$ is not expressible in WE + LEN + REG over $\Sigma$.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md)

## Proof depends on

- [A regular language not expressible by word equations with length constraints](regular-language-not-expressible-with-length-constraints.md)
- [A language with a central letter not expressible by word equations with regular constraints](central-letter-language-not-expressible-with-regular-constraints.md)
- [A recursively enumerable language not expressible by word equations with length and regular constraints](re-language-not-expressible-with-length-and-regular-constraints.md)

## Proof outline

The inclusions between the four logics hold by definition, and every language they express is recursively enumerable: enumerate the tuples of words over $\Sigma$ assigned to the finitely many variables that occur in the formula, check the formula on each tuple, and output the word assigned to the distinguished variable whenever the formula holds. (Each such tuple extends to an assignment, with the empty word for all other variables.) For distinct letters $a, b, c$ of $\Sigma$, the language $\{vc : v \in \{a, b\}^*\}$ is expressed in WE + REG by the single atom $x \in \{a, b\}^* c$, and [no formula of WE + LEN expresses it](regular-language-not-expressible-with-length-constraints.md). The language $\{ucv : u, v \in \Sigma^*,\ |u| = |v|\}$ is expressed in WE + LEN by $x$ in $x \doteq ucv \wedge |u| - |v| = 0$, with variables $u$ and $v$, and [no formula of WE + REG expresses it](central-letter-language-not-expressible-with-regular-constraints.md). So neither of the two middle classes contains the other. Both contain $\mathcal L_\Sigma(\text{WE})$ and lie in $\mathcal L_\Sigma(\text{WE + LEN + REG})$, so these four inclusions are strict. For the alphabet of six letters, the strictness of the last inclusion is [a theorem of its own](re-language-not-expressible-with-length-and-regular-constraints.md).

## Expansion

One step has no page yet: for every sufficiently large finite alphabet $\Sigma$, some recursively enumerable language over $\Sigma$ is not expressible in WE + LEN + REG over $\Sigma$. The [page on the six letters](re-language-not-expressible-with-length-and-regular-constraints.md) covers one alphabet only, and renaming its letters does not settle larger ones: over a larger alphabet the auxiliary variables of a formula may take values that contain the additional letters, so more languages over the six letters could be expressible. A good expansion adds a page for the separation over each fixed sufficiently large alphabet, with the auxiliary variables ranging over all words over that alphabet, and lists it under `## Proof depends on`.

## Remarks

The source's claims beyond the statement above. Theorem 4 of Day, Ganesh, Grewal, Konefal and Manea (p. 349) gives all three inclusions as strict, and the two middle classes as incomparable. The two witness languages over large alphabets, on the first two pages listed above, supply the incomparability. For the strictness of the last inclusion its proof refers to their Theorem 3, whose proof (p. 339) works over the six letters $a$, $b$, $c$, $d$, `@` and `$`. So Theorem 4 is the source for the last inclusion over sufficiently large alphabets, and the page on the six letters records the case that the proof of Theorem 3 treats; the Expansion names the step between them.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Remark 1 (a sufficiently large alphabet), Theorem 4 and its proof, Section 3 (opening paragraph, p. 337: every expressed language is recursively enumerable, and the strict inclusions of L(WE) from Karhumäki, Mignosi and Plandowski and from Büchi and Senger; and the paragraph before Lemma 6), Lemma 6, Lemma 8 and Theorem 3.
